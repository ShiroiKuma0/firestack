// Copyright (c) 2024 RethinkDNS and its authors.
//
// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.

package intra

import (
	"context"
	"fmt"
	"math/rand"
	"net"
	"net/netip"
	"strconv"
	"strings"
	"sync"
	"sync/atomic"
	"time"

	"slices"

	"github.com/celzero/firestack/intra/core"
	"github.com/celzero/firestack/intra/dialers"
	"github.com/celzero/firestack/intra/dnsx"
	"github.com/celzero/firestack/intra/ipn"
	"github.com/celzero/firestack/intra/log"
	"github.com/celzero/firestack/intra/netstack"
	"github.com/celzero/firestack/intra/netstat"
	"github.com/celzero/firestack/intra/protect"
	"github.com/celzero/firestack/intra/settings"
)

const (
	smmchSize       = 256 // some comfortably high number
	UNKNOWN_UID     = core.UNKNOWN_UID
	UNKNOWN_UID_STR = core.UNKNOWN_UID_STR
	// ANDROID_UID         = core.ANDROID_UID
	ANDROID_UID_STR     = core.ANDROID_UID_STR
	UNSUPPORTED_NETWORK = core.UNSUPPORTED_NETWORK
)

var SELF_UID = protect.MyUid

const (
	HDLOK = iota
	HDLEND
)

const (
	retryTimeout = 15 * time.Second

	// onFlowTimeout takes in to account "testWithBackoff" on Kolin side (which is around 9s)
	onFlowTimeout    = 15 * time.Second
	onPreFlowTimeout = 5 * time.Second
	onInFlowTimeout  = 5 * time.Second
)

var (
	anyaddr4 = netip.IPv4Unspecified()
	anyaddr6 = netip.IPv6Unspecified()
)

var onlyExitPid = []string{ipn.Exit}

// immediate is the wait time before sending a summary to the listener.
var immediate = time.Duration(0)

// zeroListener is a no-op implementation of SocketListener.
type zeroListener struct{}

var _ FlowListener = (*zeroListener)(nil)

func (*zeroListener) Preflow(_, _ int32, _, _, _ string) *PreMark               { return nil }
func (*zeroListener) Flow(_, _ int32, _, _, _, _, _, _, _ string, _ bool) *Mark { return nil }
func (*zeroListener) Inflow(_, _ int32, _, _, _ string) *Mark                   { return nil }
func (*zeroListener) Flowing(*Mark)                                             {}
func (*zeroListener) Postflow(*FlowSummary)                                     {}

var nooplistener = new(zeroListener)

type baseHandler struct {
	proto string // tcp, udp, icmp
	ctx   context.Context

	resolver dnsx.Resolver     // dns resolver to forward queries to
	prox     ipn.ProxyProvider // proxy provider
	smmch    chan *FlowSummary
	listener FlowListener // listener for socket summaries

	conntracker core.ConnMapper              // connid -> [local,remote]
	fwtracker   *core.ExpMap[string, string] // uid+dst(domainOrIP) -> blockSecs

	ltmu        sync.RWMutex
	looptracker map[string]uint64 // dst -> count

	once sync.Once

	// fields below are mutable

	status atomic.Int32 // status of this handler
}

var _ netstack.GBaseConnHandler = (*baseHandler)(nil)

func newBaseHandler(pctx context.Context, proto string, r dnsx.Resolver, px ipn.ProxyProvider, l FlowListener) *baseHandler {
	h := &baseHandler{
		ctx:         pctx,
		proto:       proto,
		resolver:    r,
		prox:        px,
		smmch:       make(chan *FlowSummary, smmchSize),
		listener:    l,
		fwtracker:   core.NewExpiringMap[string, string](pctx, proto+".fwtrack"),
		conntracker: core.NewConnMap(proto + ".conntrack"),
		looptracker: make(map[string]uint64),
	}
	h.status.Store(HDLOK)
	context.AfterFunc(pctx, h.End)
	return h
}

// to is the local address, from is the remote address.
func (h *baseHandler) onInflow(to, from netip.AddrPort) (fm *Mark) {
	blockmode := settings.BlockMode.Load()
	fm = optionsBlock
	// BlockModeNone returns false, BlockModeSink returns true
	if blockmode == settings.BlockModeSink {
		return // blocks everything
	} // else: BlockModeNone|BlockModeFilter|BlockModeFilterProc

	uid := UNKNOWN_UID  // todo: uid only known on egress?
	nn := ntoa(h.proto) // -1 unsupported

	// inflow does not go through nat/alg/dns/proxy
	fm, ok := core.Grx(h.proto+".inflow", func(_ context.Context) (*Mark, error) {
		return h.listener.Inflow(nn, int32(uid), core.Rand64(), to.String(), from.String()), nil
	}, onInFlowTimeout)

	if !ok || fm == nil {
		fm = optionsBlock // fail-safe: block everything
		log.E("com: %s: inFlow: timeout %v <= %v", h.proto, to, from)
		return
	}
	// todo: assert fm.PID == ipn.Ingress or ipn.Block
	return
}

// onFlow calls listener.Flow to determine egress rules and routes; thread-safe.
func (h *baseHandler) onFlow(localaddr, target netip.AddrPort) (fm *Mark, undidAlg bool, ips, doms string) {
	blockmode := settings.BlockMode.Load()
	fm = optionsBlock
	// BlockModeNone returns false, BlockModeSink returns true
	if blockmode == settings.BlockModeSink {
		return // blocks
	} else if blockmode == settings.BlockModeNone {
		fm = optionsExit
	} // else: BlockModeFilter|BlockModeFilterProc

	// Implicit: BlockModeFilter or BlockModeFilterProc
	uid := UNKNOWN_UID
	preuid := UNKNOWN_UID_STR
	if blockmode == settings.BlockModeFilterProc {
		procEntry := netstat.FindProcNetEntry(h.proto, localaddr, target)
		if procEntry != nil {
			uid = procEntry.UserID
			preuid = strconv.Itoa(uid)
		} else {
			// TODO: ipmapper wouldn't call into LookupFor (instead call into LocalLookup)
			// when preuid (uid) is UNKNOWN_UID which is not what we want with ResolveFor
			// call made below; that is, we want ResolveFor to call into ipmapper to then
			// in to LookupFor so dnsx.Fixed would be the chosen transport?
			// uid = ANDROID_UID
			// preuid = ANDROID_UID_STR
		}
	}

	network := h.proto
	if network == "icmp" && target.Addr().Is6() {
		network = "icmp6"
	}
	var proto int32 = ntoa(network) // -1 unsupported

	src := localaddr.String()
	dst := target.String()

	var pdoms, blocklists string

	cid := core.Rand64()
	pre, _ := core.Grx(h.proto+".preflow", func(_ context.Context) (*PreMark, error) {
		return h.listener.Preflow(proto, int32(uid), cid, src, dst), nil
	}, onPreFlowTimeout)

	hasPre := pre != nil
	if hasPre && pre != nil /*nilaway*/ && len(pre.UID) > 0 {
		if c, cerr := strconv.Atoi(pre.UID); cerr == nil {
			uid = c
			// alg.go, for its per-uid cache, uses a special UID to denote
			// our own process (protect.UidSelf) and so make sure to use it.
			if pre.IsUidSelf {
				preuid = SELF_UID
			} else {
				preuid = pre.UID
			}
		} else {
			log.E4(cid, "com: %s: onFlow: %s preflow: uid %s is not a number; use %s; err? %v", h.proto, cid, pre.UID, uid, cerr)
		}
	}

	if log.Verbose {
		log.VV4(cid, "com: %s: onFlow: %s preflow: has? %t, preuid: %s for %s => %s", h.proto, cid, hasPre, preuid, src, dst)
	}

	// alg happens after nat64, and so, alg knows nat-ed ips and un-nats them;
	// that is, real ips ("ips") are already un-nated where applicable.
	undidAlg, ips, doms, pdoms, blocklists = h.undoAlg(target.Addr(), cid, preuid)
	// an alg ip this gateway has no record of at all: minted by a previous run of the
	// tunnel (its alg table lives in memory only, so every restart -- an app update, a
	// crash, a force-stop -- orphans the alg ips apps still hold), and handed back
	// unchanged by X as if it were a real ip. Dialing it literally goes nowhere, and
	// each attempt hangs until the dial timeout (~20s), for as long as the app keeps
	// its cached answer: minutes of dead connectivity after every restart. Fail it
	// at once instead, so the app looks the name up again. Nothing to recover from:
	// no domain is known for it (one would make it an aged-out mapping, handled below).
	orphanAlg := !undidAlg && len(doms) <= 0 && len(pdoms) <= 0 && h.isOrphanAlgSpace(target.Addr())
	if orphanAlg {
		ips = "" // nothing real to dial; listener.Flow sees an alg ip with no real ips
		log.W4(cid, "com: %s: onFlow: %s alg: orphaned alg ip %s => %s for %s (from a previous run?); reject!",
			h.proto, cid, src, dst, preuid)
	}
	hasOldIPs := len(ips) > 0
	if undidAlg && !hasOldIPs {
		// the alg mapping for target has aged out. alg.go keeps the nat entry --
		// and hence undidAlg -- for the lifetime of the tunnel, long after the ips
		// and domains inside it expire, and signals exactly that by handing back no
		// realips ("a way to signal that the alg mapping is stale", xLocked). So
		// recover the flow by re-resolving the domain the mapping was minted for,
		// instead of dropping it. Domain sources, in descending order of
		// confidence: the authoritative alg mapping; the probable (reverse) mapping
		// undoAlg already computes and which was, until now, thrown away here; and
		// the stale mapping alg.go retains for staleDomainThres but never serves
		// while translation is on.
		hasNewIPs := false
		if hasPre {
			// resolve reports whether any domain in domcsv resolved to usable ips.
			resolve := func(domcsv string) bool {
				for d := range strings.SplitSeq(domcsv, ",") {
					nodomain := len(d) <= 0
					if nodomain {
						if log.Verbose {
							logwif4(cid, len(d) <= 0)("com: %s: onFlow: %s preflow: %v from %v => %v for %s; nodomain? %t",
								h.proto, cid, domcsv, src, target, preuid, nodomain)
						}
						continue
					}
					newips, err := dialers.ResolveFor(h.resolver, d, preuid)
					ok := err == nil && len(newips) > 0
					logwif4(cid, !ok)("com: %s: onFlow: %s preflow: resolved alg domain %s? %t; new ips %v for %s => %s; preuid: %s",
						h.proto, cid, d, ok, newips, src, dst, preuid)
					if ok { // already unalg'd by ipmapper
						ips = dnsx.Netip2Csv(newips)
						// listener.Flow applies domain rules to doms; pdoms it only
						// logs. Name the domain that actually resolved, so a rule on
						// it still binds. Unspecified ips (ie a blocklisted answer)
						// count as usable on purpose: that is how the rdns verdict
						// reaches the listener -- never filter them out here.
						doms = d
						return true
					} // else: either no known transport or preflow failed
				}
				return false
			}

			hasNewIPs = resolve(doms) || resolve(pdoms)
			if !hasNewIPs { // nothing live left; ask the stale reserve for a name
				hasNewIPs = resolve(h.staleAlgDomains(target.Addr(), cid, preuid))
			}
			if !hasNewIPs {
				// last resort: the ips alg.go last knew for this mapping, kept for
				// staleXipsThres. Out of date by definition, hence only once
				// re-resolution has failed outright.
				if sips := h.staleAlgIPs(target.Addr(), cid, preuid); len(sips) > 0 {
					ips = dnsx.Netip2Csv(sips)
					hasNewIPs = true
					log.W("com: %s: onFlow: alg: re-resolve failed for %s; dialing stale ips %v for %s => %s",
						h.proto, doms, sips, src, dst)
				}
			}
		} // else: either no known transport or preflow failed

		// blocklists, read off the never-expiring nat entry, still describe this
		// domain's last answer, so they stay as they are, for attribution. The rdns
		// verdict does not ride on that string anyway: it rides on unspecified ips
		// in "ips", which a re-resolution reproduces.

		if !hasPre || !hasNewIPs {
			// nothing left to dial. Do NOT return here: fall through to
			// listener.Flow so the drop is attributed, logged and governed by the
			// user's own rules. An early return skips Flow entirely, leaving the
			// flow with no conn-id, no log row and no summary -- invisible. It is
			// forced to Block after Flow instead; see below.
			log.E4(cid, "com: %s: onFlow: %s alg, preflow? %t, ips? %t for %s; pre: %v; no ips to dial!",
				h.proto, cid, hasPre, hasNewIPs, doms, pre)
		} // else: if we've got target and/or old ips, dial them
	} else {
		if log.Debug {
			log.D4(cid, "com: %s: onFlow: %s noalg? %t or hasips? %t for %s => %s; preuid %s",
				h.proto, cid, !undidAlg, hasOldIPs, src, dst, preuid)
		}
	}

	// an app dialing a v6 alg ip gets, for real ips, only the AAAA answer that ip
	// was minted for. When the tunnel routes v6 but the network underneath has none
	// (ip version "IPv4 & IPv6" on a v4-only wifi), every one of them fails with
	// "network is unreachable" -- after netstack has already syn-acked the app, so
	// the app sees its connection reset mid-handshake and, having connected, never
	// tries the A answer itself. Hand the dial loop the domain's v4 addresses too;
	// makeIPPorts keeps the flow's own family first, so they are reached only once
	// every v6 address has failed. Done here, before listener.Flow, so the client's
	// ip rules see the addresses that may actually be dialed.
	//
	// Not only when v6 looks down underneath (v6MayBeDown): a flow may be handed
	// to a proxy that carries no v6 at all (a v4-only wireguard tunnel) while the
	// network itself has working v6 -- no proxy can then route the flow and it is
	// reset just the same (seen 2026-11-21: every v6 flow of an app bound to such
	// a tunnel, on a dual-stack mobile network). Which proxy takes the flow is not
	// known before listener.Flow, so the fallback is added for every v6 alg flow
	// while both families are in use.
	if undidAlg && hasOldIPs && hasPre && dialers.Use4() && dialers.Use6() {
		if a := target.Addr(); a.Is6() && !a.Is4In6() {
			if more := h.v4FallbackIPs(ips, doms, preuid); len(more) > 0 {
				if v6MayBeDown() {
					log.I("com: %s: onFlow: alg: v6 may be unreachable; adding v4 fallback %v for %s (%s => %s)",
						h.proto, more, doms, src, dst)
				} else if log.Debug {
					log.D("com: %s: onFlow: alg: v4 fallback %v for v6 flow to %s (%s => %s)",
						h.proto, more, doms, src, dst)
				}
				ips = ips + "," + dnsx.Netip2Csv(more)
			}
		}
	}

	if log.Debug && (len(ips) <= 0 || len(doms) <= 0) {
		log.D4(cid, "com: %s: onFlow: %s no realips(%s) or domains(%s + %s), for src=%s dst=%s; preuid=%s; alg? %t",
			h.proto, cid, ips, doms, pdoms, localaddr, target, preuid, undidAlg)
	}

	// note the loopback status before listener.Flow.
	loopback := settings.Loopingback.Load()

	fm, ok := core.Grx(h.proto+".flow", func(_ context.Context) (*Mark, error) {
		return h.listener.Flow(proto, int32(uid), cid, src, dst, ips, doms, pdoms, blocklists, undidAlg), nil
	}, onFlowTimeout)

	if fm == nil || !ok { // zeroListener returns nil
		log.W4(cid, "com: %s: onFlow: %s empty res or on flow timeout %t; block!", h.proto, cid, ok)
		fm = optionsBlock
	} else if len(fm.PIDCSV) <= 0 {
		fm.PIDCSV = ipn.Exit
		if preuid == SELF_UID {
			if loopback {
				fm.PIDCSV = ipn.Base
			} else if h.prox.AutoActive() {
				fm.PIDCSV = ipn.Auto
			}
		}
		log.E4(cid, "com: %s: onFlow: %s missing proxyid for preuid %s (%s => %s) from kt (alg: %v + %v); %s!",
			h.proto, fm.CID, preuid, src, dst, ips, doms, fm.PIDCSV)
	}
	// in loopback mode, user may have setup SELF_UID to be routed out via remote proxies.
	// in other cases, routing Rethink via remote proxies is probably a bug.
	if !loopback && preuid == SELF_UID && !ipn.IsAnyLocalProxy(strings.Split(fm.PIDCSV, ",")...) {
		egress := ipn.Exit
		if h.resolver.IsDnsAddrPort(target) {
			egress = ipn.Base // see: udp.go:dnsOverride
		}
		log.W4(cid, "com: %s: onFlow: %s preflow: preuid %s (%s => %s) is rethink (loopback? %t)! override %s to %s!",
			h.proto, fm.CID, preuid, src, dst, loopback, fm.PIDCSV, egress)
		fm.PIDCSV = egress
	}

	// an aged-out alg mapping that could not be recovered above has no address to
	// dial: makeIPPorts falls back to the (unroutable) alg ip when the ip list is
	// empty, so allowing the flow on would dial into a black hole. Block it -- but
	// only now that listener.Flow has seen it, given it a conn-id and logged it,
	// which the early return this replaces never allowed.
	if (undidAlg || orphanAlg) && len(ips) <= 0 && blockmode != settings.BlockModeNone &&
		fm != optionsBlock && fm != optionsExit {
		log.W("com: %s: onFlow: alg: no ips for %s (%s => %s); block!", h.proto, doms, src, dst)
		fm.PIDCSV = ipn.Block
	}

	return
}

// forward copies data between local and remote, and tracks the connection.
// local, wired to TUN via netstack, is either gonet.TCPConn or gonet.UDPConn.
// remote, wired to egress, is wrapped in rwext; but the underlying conn may
// be *net.TCPConn, *net.UDPConn, *demuxconn, or dialers.retrier|splitter etc.
// It also sends a summary to the listener when done. Always called in a goroutine.
func (h *baseHandler) forward(local, remote net.Conn, smm *FlowSummary) {
	cid := smm.ID
	uid := smm.UID
	pid := smm.PID
	via := strings.Join([]string{smm.Proto, smm.PID, smm.RPID, smm.ID}, ":")

	tup := conn2str(local, remote)

	h.conntracker.Track(cid, uid, pid, local, remote)
	defer h.conntracker.Untrack(cid)

	isrwext := false
	didSet := false
	timeoutsecs := 0
	// enable core.Pipe (sendfile/zero-copy) optimizations on TCP if
	// read & write deadlines are not set (as in rwext is effectively
	// a no-op) by unwrapping the underlying remote conn from rwext.
	if r, ok := remote.(rwext); ok {
		isrwext = true
		if timeoutsecs, didSet = r.SetTimeout(); didSet || timeoutsecs <= 0 {
			remote = r.Unwrap() // c may be *net.TCPConn or *demuxconn or *dialers.retrier|splitter
		}
	}
	log.I4(cid, "com: %s: forward: new conn %s rwext? %t (%T), optset? %t (%ds); %s for %s",
		h.proto, via, isrwext, remote, didSet, timeoutsecs, tup, uid)

	uploadch := make(chan ioinfo, 1)

	go upload(via, local, remote, uploadch)
	dbytes, derr := download(via, local, remote)

	uploaded := <-uploadch

	// remote conn could be dialed in to some proxy; and so,
	// its remote addr may not be the same as smm.Target
	smm.Rx = dbytes
	smm.Tx = uploaded.bytes

	h.queueSummary(smm.done(derr, uploaded.err))
}

// queueSummary queues a summary to be sent to the listener; thread-safe.
func (h *baseHandler) queueSummary(s *FlowSummary) {
	if s == nil {
		return
	}

	// go.dev/play/p/AXDdhcMu2w_k
	// even though channel done is always closed before ch, we still
	// see panic from the select statement writing to ch; and hence
	// the need to have this nested select statement.

	// log.VV("com: %s: queueSummary: %x %x %s", h.proto, h.smmch, h.ctx, s.ID)
	select {
	case <-h.ctx.Done():
		if log.Debug {
			log.D4(s.ID, "%s: queueSummary: end: %s", h.proto, s)
		}
	default:
		select {
		case <-h.ctx.Done():
		case h.smmch <- s:
		default:
			log.W4(s.ID, "com: %s: sendSummary: dropped: %s", h.proto, s)
		}
	}
}

// must be called from a goroutine; loops reading from ch until done is closed.
func (h *baseHandler) processSummaries() {
	defer core.Recover(core.DontExit, "c.sendSummary")

	for {
		select {
		case <-h.ctx.Done():
			return
		case s, ok := <-h.smmch:
			if !ok {
				return // channel closed by End()
			}
			if s != nil && len(s.ID) > 0 {
				h.sendSummary(s, immediate)
			}
		}
	}
}

// sendSummary sends a summary to the listener; thread-safe.
func (h *baseHandler) sendSummary(s *FlowSummary, after time.Duration) {
	defer core.Recover(core.DontExit, "c.sendNotif: "+s.ID)

	if after > 0 {
		// sleep a bit to avoid scenario where kotlin-land
		// hasn't yet had the chance to persist info about
		// this conn (cid) to meaninfully process its summary
		time.Sleep(after)
	}

	if log.Verbose {
		log.VV4(s.ID, "com: %s: end? sendNotif: %s", h.proto, s)
	}
	h.listener.Postflow(s) // s.Duration may be uninitialized (zero)
}

// OpenConns implements netstack.GBaseConnHandler
func (h *baseHandler) OpenConns() string {
	return fmt.Sprintf("%d | %s", h.conntracker.Len()/2, h.conntracker.String())
}

// CloseConns implements netstack.GBaseConnHandler
func (h *baseHandler) CloseConns(cidsOrPidsOrUids []string) (closedCids []string) {
	if len(cidsOrPidsOrUids) <= 0 {
		closedCids = h.conntracker.Clear()
	} else {
		closedCids = h.conntracker.UntrackBatch(cidsOrPidsOrUids)
	}

	log.I("com: %s: conns closed %d/%d", h.proto, len(closedCids), len(cidsOrPidsOrUids))
	return closedCids
}

//share.google/aimode/0batTQzf4syXGLlQv

// aux is usually dst domains, ip, ip:port
func (h *baseHandler) flowID(uid string, aux ...string) (fid string) {
	if len(uid) <= 0 { // uid may be empty
		uid = UNKNOWN_UID_STR
	} // or: uid may be unknown
	aux = append(aux, uid)
	return strings.Join(aux, "/")
}

func (h *baseHandler) stall(flowid string) (secs uint32) {
	if n := h.fwtracker.Get(flowid); n <= 0 {
		secs = 0 // no stall
	} else if n > 30 {
		secs = 30 // max up to 30s
	} else if n < 5 {
		secs = (rand.Uint32() % 5) + 1 // up to 5s
	} else {
		secs = n
	}
	// track uid->target for n secs, or 30s if n is 0
	life30s := ((29 + secs) % 30) + 1
	newlife := time.Duration(life30s) * time.Second
	h.fwtracker.Set(flowid, newlife)
	if secs > 0 {
		w := time.Duration(secs) * time.Second
		time.Sleep(w)
	}
	return
}

func (h *baseHandler) loopAssoc(smm *FlowSummary) (y bool) {
	if smm == nil || smm.UID != SELF_UID || ipn.Exit == smm.PID || len(smm.Target) <= 0 {
		return false
	}
	h.ltmu.Lock()
	defer h.ltmu.Unlock()

	if settings.Loopingback.Load() {
		if len(h.looptracker) > 0 {
			clear(h.looptracker)
		}
		return false
	}

	k := looptrackerKey(smm)
	v, loaded := h.looptracker[k]
	if !loaded {
		h.looptracker[k] = 1
	} else {
		h.looptracker[k] = v + 1
	}
	return true
}

func (h *baseHandler) loopDetected(smm *FlowSummary) (y bool) {
	if smm == nil || smm.UID != SELF_UID || ipn.Exit == smm.PID || len(smm.Target) <= 0 {
		return false
	}
	h.ltmu.RLock()
	defer h.ltmu.RUnlock()

	if v, ok := h.looptracker[looptrackerKey(smm)]; ok {
		return v >= 1
	}
	return false
}

func (h *baseHandler) loopUnassoc(smm *FlowSummary) (y bool) {
	if smm == nil || smm.UID != SELF_UID || ipn.Exit == smm.PID || len(smm.Target) <= 0 {
		return false
	}

	h.ltmu.Lock()
	defer h.ltmu.Unlock()
	if !settings.Loopingback.Load() {
		if len(h.looptracker) > 0 {
			clear(h.looptracker)
		}
		return false
	}

	k := looptrackerKey(smm)
	v, loaded := h.looptracker[k]
	if !loaded {
		return false
	}
	if v <= 1 {
		delete(h.looptracker, k)
	} else {
		h.looptracker[k] = v - 1
	}
	return true
}

func (h *baseHandler) isDNS(addr netip.AddrPort) bool {
	return addr.IsValid() && h.resolver.IsDnsAddrPort(addr)
}

func (h *baseHandler) dnsOverride(conn net.Conn, uid string, smm *FlowSummary) bool {
	// addr with zone information removed; see: netip.ParseAddrPort which h.resolver relies on
	// addr2 := &net.TCPAddr{IP: addr.IP, Port: addr.Port}
	// conn closed by the resolver
	fid := smm.ID // flow ID that spawned this DNS query
	core.Gx(h.proto+".dns", func() {
		// SocketSummary is not meant to be used by the listener; x.DNSSummary is
		// but call into PostFlow & OnSocketClosed anyway, to avoid ambiguities
		// on which sockets / sessions are still active.
		rx, tx, errs := h.resolver.Serve(h.proto, conn, uid, fid)
		smm.Rx = rx
		smm.Tx = tx
		// smm.Rtt
		// smm.Target = DNS resolver?
		h.listener.Postflow(smm.done(errs...))
	})
	return true
}

// End implements netstack.GBaseConnHandler
func (h *baseHandler) End() {
	h.once.Do(func() {
		h.CloseConns(nil)
		h.status.Store(HDLEND)
		close(h.smmch) // close listener chan
		log.I("com: %s: handler end %x %x", h.proto, h.ctx, h.smmch)
	})
}

// Reset implements [netstack.GBaseConnHandler].
func (h *baseHandler) Reset() {
	if h == nil {
		return
	}
	// handlers may be shared across restarts (see: rtunnel.Restart)
	// Stale per-stack state (open conns, loop-detection counts)
	// from the previous stack need not carry over. Unlike End(),
	// Reset is not terminal: smmch stays open.
	h.CloseConns(nil) // close all conns tracked from the old stack
	h.ltmu.Lock()
	clear(h.looptracker) // reset loop-detection counts
	h.ltmu.Unlock()
	h.status.Store(HDLOK) // re-arm
	log.I("com: %s: handler reset", h.proto)
}

// upload copies data from remote to local, and returns the number of bytes copied and error, if any.
// TODO: Propagate TCP RST using local.Abort(), on appropriate errors.
func upload(id string, local, remote net.Conn, ioch chan<- ioinfo) {
	defer core.Recover(core.Exit11, "c.upload."+id)
	defer core.CloseOp(local, core.CopR)
	defer core.CloseOp(remote, core.CopW)
	defer close(ioch)

	n, err := core.Pipe(remote, local)

	if log.Debug {
		log.D("com: %s upload(%d) done(%v) b/w %s",
			id, n, err, conn2str(local, remote))
	}
	ioch <- ioinfo{n, err}
}

// download copies data from local to remote, and returns the number of bytes copied and error, if any.
func download(id string, local, remote net.Conn) (n int64, err error) {
	defer core.CloseOp(local, core.CopW)
	defer core.CloseOp(remote, core.CopR)

	n, err = core.Pipe(local, remote)

	if log.Debug {
		log.D("com: %s download(%d) done(%v) b/w %s",
			id, n, err, conn2str(local, remote))
	}
	return
}

// oneRealIPPort returns the first valid AddrPort from realips, or origipp if none are valid.
func (h *baseHandler) oneRealIPPort(realips []netip.Addr, origipp netip.AddrPort, maybeIncludeOrig bool) netip.AddrPort {
	if len(realips) <= 0 {
		return origipp
	}
	if first := makeIPPorts(h.resolver, realips, origipp, maybeIncludeOrig, 1); len(first) > 0 {
		return first[0]
	}
	return origipp
}

func makeAnyAddrPort(origipp netip.AddrPort) netip.AddrPort {
	if !origipp.IsValid() {
		return origipp
	}
	if origipp.Addr().Is4() {
		return netip.AddrPortFrom(anyaddr4, origipp.Port())
	}
	return netip.AddrPortFrom(anyaddr6, origipp.Port())
}

// lastV6Unreach is when (unix nanos) an egress dial to a v6 address last failed
// for want of a route; zero if the last v6 dial went through.
var lastV6Unreach atomic.Int64

// v6UnreachWindow is how long one such failure keeps v4 fallbacks coming; past
// it a v6 flow is dialed on its own again, which re-tests the network.
const v6UnreachWindow = 10 * time.Minute

// noteV6Dial records the outcome of an egress dial, if dst is a v6 address.
func noteV6Dial(dst netip.Addr, err error) {
	if !dst.Is6() || dst.Is4In6() {
		return
	}
	if err == nil {
		lastV6Unreach.Store(0)
	} else if strings.Contains(err.Error(), "network is unreachable") {
		lastV6Unreach.Store(time.Now().UnixNano())
	}
}

// v6MayBeDown reports whether dialing v6 is likely to fail for want of a v6
// network: either the client says a family is missing while both are in use
// (PtModeForce), or a v6 dial was recently refused with "network is unreachable".
func v6MayBeDown() bool {
	if !dialers.Use4() || !dialers.Use6() {
		return false // single-family tunnels are filtered / translated elsewhere
	}
	if settings.PtMode.Load() == settings.PtModeForce {
		return true
	}
	t := lastV6Unreach.Load()
	return t > 0 && time.Since(time.Unix(0, t)) < v6UnreachWindow
}

// maxV4Fallback caps the v4 addresses added to a v6 alg flow.
const maxV4Fallback = 4

// v4FallbackIPs returns the v4 addresses of the domains in domcsv, if ipcsv (the
// real ips of a v6 alg flow) holds nothing but usable v6 addresses. An
// unspecified ip in ipcsv is a blocklist verdict and is left alone.
func (h *baseHandler) v4FallbackIPs(ipcsv, domcsv, uid string) (out []netip.Addr) {
	if len(ipcsv) <= 0 || len(domcsv) <= 0 {
		return
	}
	for _, ip := range dnsx.Csv2Netip(ipcsv) {
		if !ipok(ip) || ip.Unmap().Is4() {
			return
		}
	}
	for d := range strings.SplitSeq(domcsv, ",") {
		if len(d) <= 0 {
			continue
		}
		newips, err := dialers.ResolveFor(h.resolver, d, uid)
		if err != nil {
			continue
		}
		for _, ip := range newips {
			if ip = ip.Unmap(); ipok(ip) && ip.Is4() && !slices.Contains(out, ip) {
				if out = append(out, ip); len(out) >= maxV4Fallback {
					return
				}
			}
		}
	}
	return
}

// makeIPPorts returns a slice of valid, non-zero at most cap AddrPorts.
// The first element may be origipp AddrPort, if realips is empty or contains only unspecified IPs.
// or maybeIncludeOrig is true and origipp's IP family is included in dialer's current config.
// It may add DNS64 prefix of the local network to IPv4 addresses.
func makeIPPorts(r dnsx.Resolver, ips []netip.Addr, origipp netip.AddrPort, maybeIncludeOrig bool, cap int) []netip.AddrPort {
	// client sets force46 is true if the dialers report v4 but the underlying network is v6
	force46 := settings.PtMode.Load() == settings.PtModeForce || settings.PtMode.Load() == settings.PtModeForce46
	use4 := dialers.Use4()
	use6 := dialers.Use6()
	only6 := !use4 && use6
	orig4 := origipp.Addr().Is4()
	orig6 := origipp.Addr().Is6()

	use46 := use4 && use6
	if use4 && use6 {
		// happy-eyeballs from clients should take care of dialing both
		// families when both v4 and v6 routes are available.
		use4 = orig4
		use6 = orig6
	}

	if cap <= 0 || cap > len(ips) {
		cap = len(ips)
	}

	origip := origipp.Addr()
	origport := origipp.Port()

	var origipp46 netip.AddrPort
	if v := origipp.Addr(); v.Is4() {
		if v6 := r.X46(dnsx.System, v); ipok(v6) {
			origipp46 = netip.AddrPortFrom(v6, origport)
		}
	}

	useOrig46 := orig4 && (only6 || force46) && ipok(origipp46.Addr())
	willIncludeOrig := maybeIncludeOrig && ((use4 && orig4) || (use6 && orig6))
	out := make([]netip.AddrPort, 0, cap)
	// override alg-ip with the first real-ip
	for _, v := range ips { // may contain unspecifed ips
		if len(out) >= cap {
			break
		}
		if v == origip && willIncludeOrig {
			// skip duplicate of origipp which will be included later
			continue
		}
		if ipok(v) {
			if v.Is4() && (only6 || force46) {
				if v6 := r.X46(dnsx.System, v); ipok(v6) {
					v = v6
				}
			}
			out = append(out, netip.AddrPortFrom(v, origport))
		} // else: discard ip
	}

	if log.Verbose {
		log.V("com: makeIPPorts(v4? %t, v6? %t, 46? %t) for %v [orig46? %t %v]; tot: %d; in: %v, out: %v",
			use4, use6, force46, origipp, useOrig46, origipp46, len(ips), ips, out)
	}
	if len(out) > 0 {
		s := core.ShuffleInPlace(out)
		if use46 {
			// the flow's own family first: the other one is there as a fallback
			// (see v4FallbackIPs), not to be picked at random ahead of it.
			slices.SortStableFunc(s, func(a, b netip.AddrPort) int {
				asame := a.Addr().Unmap().Is4() == orig4
				bsame := b.Addr().Unmap().Is4() == orig4
				if asame == bsame {
					return 0
				} else if asame {
					return -1
				}
				return 1
			})
		}
		if willIncludeOrig {
			if useOrig46 {
				s = append([]netip.AddrPort{origipp46, origipp}, s...)
			} else {
				s = append([]netip.AddrPort{origipp}, s...)
			}
		}
		return s
	}

	if useOrig46 {
		return []netip.AddrPort{origipp46, origipp}
	}
	return []netip.AddrPort{origipp}
}

func ipok(v netip.Addr) bool {
	return v.IsValid() && !v.IsUnspecified()
}

// algip may or may not be an actual alg ip.
// returned realips may be incoming algip itself or translated from algip,
// depending on whether alg is enabled (ref: undidAlg).
func (h *baseHandler) undoAlg(maybeAlg netip.Addr, cid, uid string) (undidAlg bool, realips, domains, probableDomains, blocklists string) {
	const forcePTR = true // force PTR (realip => algans) translation?
	anyTransport := dnsx.NoDNS
	r := h.resolver
	gw := r.Gateway()

	ipok := ipok(maybeAlg)
	didForce := false
	hasreal := false
	if ipok && gw != nil {
		domains, didForce = gw.PTR(maybeAlg, cid, uid, anyTransport, !forcePTR) // does NAT (algip => algans) translation
		if !didForce && len(domains) <= 0 {
			probableDomains, _ = gw.PTR(maybeAlg, cid, uid, anyTransport, forcePTR)
		}
		var ips []netip.Addr
		// ips will contain the incoming "algip" arg, in cases where alg is NOT enabled.
		ips, undidAlg = gw.X(maybeAlg, cid, uid)
		realips = dnsx.Netip2Csv(ips)
		hasreal = len(realips) > 0
		blocklists = gw.RDNSBL(maybeAlg)
	}
	// pick up corresponding domains from dialer's ipmap cache if none from gw.PTR
	if ipok && len(domains) <= 0 && len(probableDomains) <= 0 {
		if hosts := dialers.Ptr(maybeAlg); len(hosts) > 0 {
			probableDomains = strings.Join(hosts, ",")
		}
		if uid == SELF_UID {
			domains = probableDomains
			probableDomains = ""
		}
	}

	logwif4(cid, !hasreal)("com: %s: alg: undoAlg: for [%s] (gw? %t ok? %t, force? %t, withForce? %t) %s => %v (for %s + %s / block: %s)",
		h.proto, uid, gw != nil, undidAlg, didForce, forcePTR, maybeAlg, realips, domains, probableDomains, blocklists)
	return
}

// isOrphanAlgSpace reports whether ip lies in the gateway's alg space: always for the
// ip6 alg prefix, which nothing else uses, but for 100.64.0.0/10 only while alg
// translation is on -- off, an address there is a real carrier-grade-NAT or overlay
// peer, not an orphan.
func (h *baseHandler) isOrphanAlgSpace(ip netip.Addr) bool {
	gw := h.resolver.Gateway()
	if gw == nil {
		return false
	}
	return dnsx.IsAlgSpace(ip, gw.Translating())
}

// staleAlgDomains returns the domains the gateway still holds for an aged-out
// alg ip, from the stale reserve (staleDomainThres) that PTR never serves while
// alg translation is on. It is what makes such a mapping re-resolvable instead
// of un-dialable; see dnsx.Gateway.PTRStale.
func (h *baseHandler) staleAlgDomains(maybeAlg netip.Addr, cid, uid string) (domains string) {
	gw := h.resolver.Gateway()
	if gw == nil || !ipok(maybeAlg) {
		return
	}
	domains = gw.PTRStale(maybeAlg, cid, uid, dnsx.NoDNS)
	logwif(len(domains) <= 0)("com: %s: alg: stale domains for %v [%s]: %s", h.proto, maybeAlg, uid, domains)
	return
}

// staleAlgIPs is the last-resort counterpart of staleAlgDomains: the real ips
// the gateway last knew for an aged-out alg ip (kept for staleXipsThres). They
// may name addresses the domain no longer uses, so callers must prefer a fresh
// re-resolution and fall back to these only when that yields nothing.
func (h *baseHandler) staleAlgIPs(maybeAlg netip.Addr, cid, uid string) (ips []netip.Addr) {
	gw := h.resolver.Gateway()
	if gw == nil || !ipok(maybeAlg) {
		return
	}
	ips, _ = gw.XStale(maybeAlg, cid, uid)
	return
}

// filterFamilyForDialingWithFailSafe filters out invalid IPs and IPs that are not
// of the family that the dialer is configured to use, and includes one excluded IP as a fail-safe if needed.
func (h *baseHandler) filterFamilyForDialingWithFailSafe(ipcsv string) (included []netip.Addr, excluded []netip.Addr, excludedIsIncluded bool) {
	included, excluded, excludedIsIncluded = filterFamilyForDialing(h.resolver, ipcsv)
	if !excludedIsIncluded && len(excluded) > 0 && len(included) > 0 {
		ptmode := settings.PtMode.Load()
		if ptmode == settings.PtModeForce || ptmode == settings.PtModeForce46 {
			// when PtMode forces protocol translation, include up to len(included)
			// excluded IPs so that both families are available for Happy Eyeballs
			n := min(len(included), len(excluded))
			included = append(included, excluded[:n]...)
			excluded = nil
		} else {
			// if not falling back, then include one excluded ip as a fail-safe
			included = append(included, core.ChooseOne(excluded))
		}
	}
	return included, excluded, excludedIsIncluded
}

// filterFamilyForDialing filters out invalid IPs and IPs that are not
// of the family that the dialer is configured to use.
func filterFamilyForDialing(r dnsx.Resolver, ipcsv string) (included []netip.Addr, excluded []netip.Addr, excludedIsIncluded bool) {
	if len(ipcsv) <= 0 {
		return
	}
	ips := dnsx.Csv2Netip(ipcsv)
	// assume ipv4 is available on ipv6-only network by the way of
	// any of the 4to6 mechanisms like 464Xlat, DNS64/NAT64, Teredo etc.
	use4 := dialers.Use4()
	use6 := dialers.Use6()
	has4 := false // filtered has v4?
	has6 := false // filtered has v6?
	invalids := 0
	var filtered, unfiltered []netip.Addr
	for _, ip := range ips {
		if !ip.IsValid() {
			invalids++
			continue
		}
		if use4 && ip.Is4() {
			filtered = append(filtered, ip)
			has4 = true
		} else if use6 && ip.Is6() {
			filtered = append(filtered, ip)
			has6 = true
		} else if ipok(ip) {
			// TODO: always include unspecified IPs as it is used by the client to make block/no-block decisions?
			// The above is not true anymore?
			unfiltered = append(unfiltered, ip)
		}
	}
	translated := true
	cantranslate := settings.PtMode.Load() != settings.PtModeNone
	if cantranslate && len(filtered) <= 0 && len(unfiltered) > 0 && !has6 {
		// apply current dns64 prefix since there's no other v6 to dial
		for _, ip := range ips {
			if ip.Is4() {
				if v6 := r.X46(dnsx.System, ip); ipok(v6) {
					unfiltered = append(unfiltered, v6)
					translated = true
				}
			}
		}
	}
	// fail open: if no ipv4 then fallback to ipv6, and vice-versa.
	if len(filtered) <= 0 {
		excludedIsIncluded = true
		filtered = unfiltered
		unfiltered = nil
	}
	logwif(len(filtered) <= 0)("com: filterFamily(v4? %t / has4? %t, v6? %t / has6? %t, x? %t, fallback? %t): filtered: %d/%d; in: %v, out: %v, ignored: %v + %d",
		use4, has4, use6, has6, translated, excludedIsIncluded, len(filtered), len(ips), ips, filtered, unfiltered, invalids)
	return filtered, unfiltered, excludedIsIncluded
}

// returns conn-id, user-id, flow-id.
// all four values may be empty.
func (h *baseHandler) judge(decision *Mark, aux ...string) (cid, uid, fid string, pids []string) {
	if decision == nil {
		return
	}

	if len(decision.UID) > 0 {
		uid = decision.UID // may be SELF_UID or UNKNOWN_UID_STR
	} else {
		uid = UNKNOWN_UID_STR
	}
	cid = decision.CID
	fid = h.flowID(uid, aux...)

	if len(decision.PIDCSV) > 0 {
		for v := range strings.SplitSeq(decision.PIDCSV, ",") {
			v = strings.TrimSpace(v)
			if v == ipn.Block { // block overrides all other pids
				pids = []string{ipn.Block}
				return
			}
			if len(v) > 0 {
				pids = append(pids, v)
			}
		}
	}

	return
}

// maybeReplaceDest replaces the target AddrPort with the IP in res, if res.IP is set and valid.
func (h *baseHandler) maybeReplaceDest(res *Mark, target *netip.AddrPort) {
	if len(res.IP) <= 0 {
		return
	} else if resip, err := netip.ParseAddr(res.IP); resip.IsValid() && err == nil {
		// if res.IP is set, then use it as the target
		if log.Debug {
			log.D4(res.CID, "%s: proxy: %s %s target instead of %s",
				h.proto, res.CID, resip, target)
		}
		*target = netip.AddrPortFrom(resip, target.Port())
	}
}

func (h *baseHandler) flowing(smm *FlowSummary) {
	h.listener.Flowing(smm.postMark())
}

func conn2str(a net.Conn, b net.Conn) string {
	ar := a.RemoteAddr()
	br := b.RemoteAddr()
	al := a.LocalAddr()
	bl := b.LocalAddr()
	// may empty out? go.dev/blog/unique
	// (a footnote about interning strings)
	s := core.UniqStr(fmt.Sprintf("a(%v->%v) => b(%v<-%v)", al, ar, bl, br))
	return s
}

func clos(c ...core.MinConn) {
	core.CloseConn(c...)
}

// ntoa returns the IP protocol number for the given network string.
func ntoa(n string) int32 {
	switch n {
	case "udp", "udp6", "udp4":
		return 17
	case "tcp", "tcp6", "tcp4":
		return 6
	case "icmp", "icmp4":
		return 1
	case "icmp6":
		return 58
	}
	return UNSUPPORTED_NETWORK
}

func isAnyBlockPid(pids []string) bool {
	return containsPid(pids, ipn.Block)
}

func isAnyBasePid(pids []string) bool {
	return containsPid(pids, ipn.Base)
}

func containsPid(pids []string, pid string) bool {
	return slices.Contains(pids, pid)
}

// TODO: loop tracker key must account for proto:ip:port not just proto:ip
func looptrackerKey(smm *FlowSummary) string {
	return smm.Proto + ":" + smm.Target
}

func extendc(c net.Conn, r time.Duration, w time.Duration) {
	if c != nil {
		if r == w {
			extend(c, r)
		} else {
			extendr(c, r)
			extendw(c, w)
		}
	}
}

func extend(c core.MinConn, t time.Duration) {
	if c != nil && core.IsNotNil(c) {
		if t.Milliseconds() <= 0 {
			_ = c.SetDeadline(time.Time{})
		} else {
			_ = c.SetDeadline(time.Now().Add(t))
		}
	}
}

func extendr(c core.MinConn, t time.Duration) {
	if c != nil && core.IsNotNil(c) {
		if t.Milliseconds() <= 0 {
			_ = c.SetDeadline(time.Time{})
		} else {
			_ = c.SetReadDeadline(time.Now().Add(t))
		}
	}
}

func extendw(c core.MinConn, t time.Duration) {
	if c != nil && core.IsNotNil(c) {
		if t.Milliseconds() <= 0 {
			_ = c.SetDeadline(time.Time{})
		} else {
			_ = c.SetWriteDeadline(time.Now().Add(t))
		}
	}
}

func anyaddrFor(ipp netip.AddrPort) (proto, anyaddr string) {
	return ipn.AnyAddrForUDP(ipp)
}

func logev4(key string, err error) log.LogFn {
	if err == nil {
		return func(msg string, args ...any) { log.VV4(key, msg, args...) }
	}
	return func(msg string, args ...any) { log.E4(key, msg, args...) }
}

func logei(err error) log.LogFn {
	f := log.E
	if err == nil {
		f = log.I
	}
	return f
}

func logei4(key string, err error) log.LogFn {
	if err == nil {
		return func(msg string, args ...any) { log.I4(key, msg, args...) }
	}
	return func(msg string, args ...any) { log.E4(key, msg, args...) }
}

func logwif4(key string, cond bool) log.LogFn {
	if cond {
		return func(msg string, args ...any) { log.W4(key, msg, args...) }
	}
	return func(msg string, args ...any) { log.VV4(key, msg, args...) }
}

func logwif(cond bool) log.LogFn {
	if cond {
		return log.W
	}
	return log.VV
}

func logiif(cond bool) log.LogFn {
	if cond {
		return log.I
	}
	return log.VV
}

func pidstr(p ipn.Proxy) string {
	if p == nil {
		return ""
	}
	return p.ID()
}
