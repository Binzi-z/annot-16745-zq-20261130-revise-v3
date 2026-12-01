package gate

// Certificate checker.
//
// Safety argument. A certificate is accepted only if the checker rebuilds the
// whole chain without trusting any certificate text:
//
//   (1) INIT      the entry block's asserted state follows from the universal
//                 input state (every input, not a sample);
//   (2) TRANSFER  for every control-flow edge P -g-> Q, assuming only P's
//                 asserted state and executing P, the guard-refined result
//                 entails Q's asserted state. For a loop header Q the
//                 conclusion is Q's breakpoint; otherwise Q's invariant;
//   (3) HEADER    a header's invariant is entailed by its breakpoint, so the
//                 breakpoint, once established inductively, licenses the
//                 invariant downstream;
//   (4) PUBLISH   at every reachable publish, assuming only the block's
//                 asserted invariant, the published abstract signal's tag set
//                 is disjoint from the restricted labels.
//
// Each step is a one-block / one-edge obligation with a self-contained
// statement, so a failure can be reviewed independently of the rest. The
// checker never treats a certificate claim as a fact; every claim is either
// proved from the domain transfer or reported.
//
// Mismatches are classified:
//   - omitted : a claim needed for the proof is absent (verdict:
//               certificate-omission) — the gate must not accept, but no
//               false claim was made;
//   - refuted : a claim that was actually made is false under the universal
//               input state (verdict: safety-violation) — the certificate
//               asserts something the program does not satisfy.

import (
	"crypto/sha256"
	"encoding/hex"
	"fmt"
	"sort"
	"strings"
)

// Verdict is the overall outcome.
type Verdict string

const (
	VerdictOK        Verdict = "ok"
	VerdictOmission  Verdict = "certificate-omission"
	VerdictViolation Verdict = "safety-violation"
)

// ObligationKind labels one independently reviewable proof step.
type ObligationKind string

const (
	KindInit             ObligationKind = "init"
	KindInvariantAbsent  ObligationKind = "invariant-absent"
	KindBreakpointAbsent ObligationKind = "breakpoint-absent"
	KindBreakpointUse    ObligationKind = "breakpoint-use"
	KindEdge             ObligationKind = "edge-transfer"
	KindPublish          ObligationKind = "publish-safety"
	KindPrune            ObligationKind = "path-prune"
)

// ObligationStatus is the outcome of one obligation.
type ObligationStatus string

const (
	StatusOK      ObligationStatus = "ok"
	StatusOmitted ObligationStatus = "omitted" // needed claim absent
	StatusRefuted ObligationStatus = "refuted" // claim present but false
	StatusBlocked ObligationStatus = "blocked" // depends on an omitted claim
)

// Obligation is one proof step with a self-contained statement.
type Obligation struct {
	ID        string           `json:"id"`
	Kind      ObligationKind   `json:"kind"`
	Block     string           `json:"block,omitempty"`
	Edge      string           `json:"edge,omitempty"`
	Where     int              `json:"where"` // instruction index or block head
	Statement string           `json:"statement"`
	Status    ObligationStatus `json:"status"`
	Detail    string           `json:"detail,omitempty"`
	CacheKey  string           `json:"-"`

	wasReused bool
	order     orderKey
}

type orderKey struct {
	pos   int
	phase int
	sub   int
}

// Leak records a restricted label reaching a reachable public point. It is
// produced by the certificate-free traversal, not by the certificate.
type Leak struct {
	Index      int      `json:"index"`
	Block      string   `json:"block"`
	Channel    string   `json:"channel"`
	Restricted []string `json:"restricted"`
}

// ReproofStats measures incremental re-checking after a certificate edit.
type ReproofStats struct {
	Total       int      `json:"total"`
	Cacheable   int      `json:"cacheable"`
	Reused      int      `json:"reused"`
	Reproved    int      `json:"reproved"`
	ReusedIDs   []string `json:"reused_ids,omitempty"`
	ReprovedIDs []string `json:"reproved_ids,omitempty"`
}

// Result is the checker's output.
type Result struct {
	Verdict     Verdict      `json:"verdict"`
	First       *Obligation  `json:"first_failure,omitempty"`
	Obligations []Obligation `json:"obligations"`
	// Leaks is the independent traversal's opinion. It is always computed, so
	// the checker can report a real leak even when the certificate is silent.
	Leaks   []Leak       `json:"leaks"`
	Reproof ReproofStats `json:"reproof"`
}

// ProofCache retains successful obligation results so a corrected certificate
// can skip re-proving unaffected nodes. Only successes are cached: a node that
// previously failed must be proved afresh.
type ProofCache struct {
	ok map[string]string
}

func NewProofCache() *ProofCache { return &ProofCache{ok: map[string]string{}} }

func (c *ProofCache) get(key string) (string, bool) {
	if c == nil {
		return "", false
	}
	d, ok := c.ok[key]
	return d, ok
}

func (c *ProofCache) put(key, detail string) {
	if c == nil {
		return
	}
	c.ok[key] = detail
}

// Check verifies cert against the validated program p. A nil cache disables
// reuse. The returned Result is deterministic for a given (p, cert).
func Check(p *Program, cert *Certificate, cache *ProofCache) *Result {
	// Index the certificate, validating its shape. Shape problems are either
	// omissions (nothing usable was supplied) or refutations (a claim is
	// structurally impossible), with their own statements.
	inv, invIssues := indexInvariants(p, cert)
	bps, bpIssues := indexBreakpoints(p, cert)
	prunes, pruneIssues := indexPrunes(p, cert)
	publicClaims := indexPublicClaims(p, cert)

	// The independent traversal ignores the certificate entirely. It supplies
	// the checker's second opinion: it can expose a real leak even when the
	// certificate is silent, and its edge feasibility can confirm or refute a
	// declared prune. It never reads certificate data.
	oracle := RunOracle(p)

	var obs []Obligation
	obs = append(obs, invIssues...)
	obs = append(obs, bpIssues...)
	obs = append(obs, pruneIssues...)

	// Reachability is refined by the declared prunes: a block reachable only
	// through a pruned edge need not be certified. Prune legality itself is
	// checked separately below, and an illegal prune is refuted there, so an
	// illegal prune cannot hide a block without also failing its own check.
	prunedKeys := map[string]struct{}{}
	for _, pr := range prunes {
		prunedKeys[Edge{From: pr.From, To: pr.To, Guard: pr.Guard}.Key()] = struct{}{}
	}
	reach := reachExcluding(p, prunedKeys)
	reachBlocks := reachableBlocksInOrder(p, reach)

	incoming := func(id string) []Edge {
		var out []Edge
		for _, e := range p.Pred[id] {
			if !reach[e.From] {
				continue
			}
			if _, pruned := prunedKeys[e.Key()]; pruned {
				continue // not a live incoming edge
			}
			out = append(out, e)
		}
		sort.Slice(out, func(i, j int) bool { return out[i].Key() < out[j].Key() })
		return out
	}

	// ---- Phase 0: entry and loop-header facts ----
	for _, id := range reachBlocks {
		b := p.ByID[id]
		isHeader := p.LoopHeader[id]
		iv, hasInv := inv[id]

		if id == p.M.Entry {
			if isHeader {
				bp, hasBP := bps[id]
				if hasBP {
					obs = append(obs, evalInitToBreakpoint(p, b, bp, cache))
				} else {
					obs = append(obs, missingBreakpoint(b))
				}
			} else if hasInv {
				obs = append(obs, evalInitToInvariant(p, b, iv, cache))
			} else {
				obs = append(obs, missingInvariant(b))
			}
		}

		if isHeader {
			bp, hasBP := bps[id]
			if !hasBP {
				obs = append(obs, missingBreakpoint(b))
				continue
			}
			if !hasInv {
				obs = append(obs, missingInvariant(b))
				continue
			}
			obs = append(obs, evalBreakpointUse(p, b, bp, iv, cache))
			for i, e := range incoming(id) {
				obs = append(obs, evalEstablish(p, e, bp, inv, reach, cache, i))
			}
			continue
		}

		if id != p.M.Entry && !hasInv {
			obs = append(obs, missingInvariant(b))
		}
	}

	// ---- Phase 1: ordinary edge transfers ----
	for _, id := range reachBlocks {
		if p.LoopHeader[id] {
			continue
		}
		if _, ok := inv[id]; !ok {
			continue
		}
		for i, e := range incoming(id) {
			obs = append(obs, evalEdge(p, e, inv, reach, cache, i))
		}
	}

	// ---- Phase 2: publish safety ----
	for _, id := range reachBlocks {
		b := p.ByID[id]
		last := p.M.Code[b.End-1]
		if last.Op != OpPublish {
			continue
		}
		iv, ok := inv[id]
		if !ok {
			obs = append(obs, missingInvariant(b))
			continue
		}
		obs = append(obs, evalPublish(p, b, iv, publicClaims, oracle, cache))
	}

	// ---- Phase 3: path-pruning legality ----
	for _, pr := range prunes {
		if !reach[pr.From] {
			continue // source unreachable; pruning is vacuous
		}
		obs = append(obs, evalPrune(p, pr, inv, oracle, cache))
	}

	// ---- Phase 2b: independent leaks are hard evidence ----
	// The certificate-free traversal is sound, so any leak it reports is a real
	// violation for some input. A public site whose block *has* an invariant is
	// already checked against the oracle inside evalPublish, so here we only
	// emit standalone leak obligations for sites that would otherwise carry no
	// publish-safety duty (their block has no invariant). This guarantees a leak
	// can never be "outvoted" by a certificate that is simply silent about it.
	for _, lk := range oracle.Leaks {
		if _, hasInv := inv[lk.Block]; hasInv {
			continue // evalPublish covers this site
		}
		obs = append(obs, Obligation{
			ID:        fmt.Sprintf("leak:%d", lk.Index),
			Kind:      KindPublish,
			Block:     lk.Block,
			Where:     lk.Index,
			Statement: fmt.Sprintf("INDEPENDENT LEAK at instruction %d in block %q (channel %q): a certificate-free traversal reaches this public point carrying restricted labels %s", lk.Index, lk.Block, lk.Channel, strSlice(lk.Restricted)),
			Status:    StatusRefuted,
			Detail:    "for some permitted input the published signal carries a restricted label",
			order:     orderKey{pos: lk.Index, phase: 2, sub: -1},
		})
	}

	sort.SliceStable(obs, func(i, j int) bool {
		a, b := obs[i].order, obs[j].order
		if a.pos != b.pos {
			return a.pos < b.pos
		}
		if a.phase != b.phase {
			return a.phase < b.phase
		}
		if a.sub != b.sub {
			return a.sub < b.sub
		}
		return obs[i].ID < obs[j].ID
	})

	res := &Result{Obligations: obs, Leaks: oracle.Leaks, Reproof: reproofFrom(obs)}
	if res.Leaks == nil {
		res.Leaks = []Leak{}
	}
	// The verdict is decided by severity, not merely by position: a refuted
	// claim is a safety violation and outranks any number of blocked/omitted
	// obligations (which are often downstream consequences of the refutation).
	// The reported first failure is still the earliest failure *of that class*,
	// so it remains a single, independently reviewable obligation.
	var firstRefuted, firstOmitted *Obligation
	for i := range obs {
		switch obs[i].Status {
		case StatusRefuted:
			if firstRefuted == nil {
				firstRefuted = &obs[i]
			}
		case StatusOmitted, StatusBlocked:
			if firstOmitted == nil {
				firstOmitted = &obs[i]
			}
		}
	}
	if firstRefuted != nil {
		res.Verdict = VerdictViolation
		res.First = firstRefuted
		return res
	}
	if firstOmitted != nil {
		res.Verdict = VerdictOmission
		res.First = firstOmitted
		return res
	}
	res.Verdict = VerdictOK
	return res
}

// ---------------------------------------------------------------------------
// Indexing and shape validation
// ---------------------------------------------------------------------------

func indexInvariants(p *Program, cert *Certificate) (map[string]Invariant, []Obligation) {
	out := map[string]Invariant{}
	var issues []Obligation
	for _, iv := range cert.Invariants {
		b, ok := p.ByID[iv.Block]
		if !ok {
			issues = append(issues, shapeIssue(iv.Block, nil, KindInvariantAbsent, StatusOmitted,
				fmt.Sprintf("invariant names block %q which does not exist", iv.Block)))
			continue
		}
		if iv.At != b.Head {
			issues = append(issues, shapeIssue(iv.Block, b, KindInvariantAbsent, StatusRefuted,
				fmt.Sprintf("invariant for block %q is stamped at instruction %d but the block head is %d (stale annotation)", iv.Block, iv.At, b.Head)))
			continue
		}
		if _, dup := out[iv.Block]; dup {
			issues = append(issues, shapeIssue(iv.Block, b, KindInvariantAbsent, StatusRefuted,
				fmt.Sprintf("duplicate invariant for block %q is ambiguous", iv.Block)))
			continue
		}
		out[iv.Block] = iv
	}
	return out, issues
}

func indexBreakpoints(p *Program, cert *Certificate) (map[string]Breakpoint, []Obligation) {
	out := map[string]Breakpoint{}
	var issues []Obligation
	for _, bp := range cert.Breakpoints {
		b, ok := p.ByID[bp.Header]
		if !ok {
			issues = append(issues, shapeIssue(bp.Header, nil, KindBreakpointAbsent, StatusOmitted,
				fmt.Sprintf("breakpoint names block %q which does not exist", bp.Header)))
			continue
		}
		if !p.LoopHeader[bp.Header] {
			issues = append(issues, shapeIssue(bp.Header, b, KindBreakpointAbsent, StatusRefuted,
				fmt.Sprintf("breakpoint at block %q is refuted: the block is not a loop header (no path returns to it)", bp.Header)))
			continue
		}
		if bp.At != b.Head {
			issues = append(issues, shapeIssue(bp.Header, b, KindBreakpointAbsent, StatusRefuted,
				fmt.Sprintf("breakpoint at block %q is stamped at instruction %d but the block head is %d (stale annotation)", bp.Header, bp.At, b.Head)))
			continue
		}
		if _, dup := out[bp.Header]; dup {
			issues = append(issues, shapeIssue(bp.Header, b, KindBreakpointAbsent, StatusRefuted,
				fmt.Sprintf("duplicate breakpoint for block %q is ambiguous", bp.Header)))
			continue
		}
		out[bp.Header] = bp
	}
	return out, issues
}

func indexPrunes(p *Program, cert *Certificate) ([]Prune, []Obligation) {
	var out []Prune
	var issues []Obligation
	seen := map[string]struct{}{}
	for _, pr := range cert.Pruned {
		b, ok := p.ByID[pr.From]
		if !ok {
			issues = append(issues, shapeIssue(pr.From, nil, KindPrune, StatusOmitted,
				fmt.Sprintf("prune names source block %q which does not exist", pr.From)))
			continue
		}
		key := Edge{From: pr.From, To: pr.To, Guard: pr.Guard}.Key()
		if _, dup := seen[key]; dup {
			issues = append(issues, shapeIssue(pr.From, b, KindPrune, StatusRefuted,
				fmt.Sprintf("duplicate prune of edge %s", key)))
			continue
		}
		seen[key] = struct{}{}
		if !edgeExists(p, pr.From, pr.To, pr.Guard) {
			issues = append(issues, shapeIssue(pr.From, b, KindPrune, StatusRefuted,
				fmt.Sprintf("prune of edge %s is refuted: no such control-flow edge", key)))
			continue
		}
		out = append(out, pr)
	}
	return out, issues
}

func indexPublicClaims(p *Program, cert *Certificate) map[int]PublicClaim {
	out := map[int]PublicClaim{}
	for _, pc := range cert.PublishedPublic {
		if pc.At < 0 || pc.At >= len(p.M.Code) {
			continue
		}
		if p.M.Code[pc.At].Op != OpPublish {
			continue
		}
		if _, dup := out[pc.At]; dup {
			continue
		}
		out[pc.At] = pc
	}
	return out
}

func shapeIssue(block string, b *Block, kind ObligationKind, status ObligationStatus, stmt string) Obligation {
	o := Obligation{
		ID:        fmt.Sprintf("%s:%s", kind, block),
		Kind:      kind,
		Block:     block,
		Statement: stmt,
		Status:    status,
	}
	if b != nil {
		o.Where = b.Head
		o.order = orderKey{pos: b.Head, phase: -1, sub: -1}
	} else {
		o.order = orderKey{pos: -1, phase: -1, sub: -1}
	}
	return o
}

// ---------------------------------------------------------------------------
// Obligation evaluation
// ---------------------------------------------------------------------------

func missingInvariant(b *Block) Obligation {
	return Obligation{
		ID:        "inv-absent:" + b.ID,
		Kind:      KindInvariantAbsent,
		Block:     b.ID,
		Where:     b.Head,
		Statement: fmt.Sprintf("block %q (instructions %d..%d) is reachable but the certificate has no invariant for it, so no state can be assumed at its entry", b.ID, b.Head, b.End-1),
		Status:    StatusOmitted,
		order:     orderKey{pos: b.Head, phase: 0, sub: 1},
	}
}

func missingBreakpoint(b *Block) Obligation {
	return Obligation{
		ID:        "bp-absent:" + b.ID,
		Kind:      KindBreakpointAbsent,
		Block:     b.ID,
		Where:     b.Head,
		Statement: fmt.Sprintf("block %q is a loop header but the certificate has no breakpoint, so its inductive summary is missing", b.ID),
		Status:    StatusOmitted,
		order:     orderKey{pos: b.Head, phase: 0, sub: 2},
	}
}

func evalInitToInvariant(p *Program, b *Block, iv Invariant, cache *ProofCache) Obligation {
	o := Obligation{ID: "init:" + b.ID, Kind: KindInit, Block: b.ID, Where: b.Head,
		order: orderKey{pos: b.Head, phase: 0, sub: 3}}
	st := p.InputState()
	resolved, err := p.resolveClaims(b.ID, iv.Claims)
	if err != nil {
		o.Status, o.Detail = StatusRefuted, err.Error()
		o.Statement = fmt.Sprintf("INIT block %q: invariant uses an unknown variable: %v", b.ID, err)
		return o
	}
	o.Statement = fmt.Sprintf("INIT block %q: the universal input state must entail {%s}", b.ID, describeClaims(iv.Claims, resolved))
	o.CacheKey = digest("init", b.ID, p.CodeHash[b.ID], st.Key(), claimsKey(iv.Claims, resolved), p.Universe.Key())
	if d, ok := cache.get(o.CacheKey); ok {
		o.Status, o.Detail, o.wasReused = StatusOK, d, true
		return o
	}
	if ok, why := claimsEntailed(st, iv.Claims, resolved); !ok {
		o.Status = StatusRefuted
		o.Detail = fmt.Sprintf("input state does not entail the invariant: %s; input state: %s", why, st.Key())
		return o
	}
	o.Status = StatusOK
	cache.put(o.CacheKey, "entailed by universal input state")
	return o
}

func evalInitToBreakpoint(p *Program, b *Block, bp Breakpoint, cache *ProofCache) Obligation {
	o := Obligation{ID: "init-bp:" + b.ID, Kind: KindInit, Block: b.ID, Where: b.Head,
		order: orderKey{pos: b.Head, phase: 0, sub: 3}}
	st := p.InputState()
	resolved, err := p.resolveClaims(b.ID, bp.Claims)
	if err != nil {
		o.Status, o.Detail = StatusRefuted, err.Error()
		o.Statement = fmt.Sprintf("INIT block %q (loop header): breakpoint uses an unknown variable: %v", b.ID, err)
		return o
	}
	o.Statement = fmt.Sprintf("INIT block %q (loop header): the universal input state must entail breakpoint {%s}", b.ID, describeClaims(bp.Claims, resolved))
	o.CacheKey = digest("init-bp", b.ID, p.CodeHash[b.ID], st.Key(), claimsKey(bp.Claims, resolved), p.Universe.Key())
	if d, ok := cache.get(o.CacheKey); ok {
		o.Status, o.Detail, o.wasReused = StatusOK, d, true
		return o
	}
	if ok, why := claimsEntailed(st, bp.Claims, resolved); !ok {
		o.Status = StatusRefuted
		o.Detail = fmt.Sprintf("input state does not entail the breakpoint: %s; input state: %s", why, st.Key())
		return o
	}
	o.Status = StatusOK
	cache.put(o.CacheKey, "entailed by universal input state")
	return o
}

func evalBreakpointUse(p *Program, b *Block, bp Breakpoint, iv Invariant, cache *ProofCache) Obligation {
	o := Obligation{ID: "bp-use:" + b.ID, Kind: KindBreakpointUse, Block: b.ID, Where: b.Head,
		order: orderKey{pos: b.Head, phase: 0, sub: 4}}
	bpResolved, bpErr := p.resolveClaims(b.ID, bp.Claims)
	ivResolved, ivErr := p.resolveClaims(b.ID, iv.Claims)
	if bpErr != nil || ivErr != nil {
		o.Status = StatusRefuted
		o.Detail = fmt.Sprintf("claim mentions an unknown variable: %v%v", bpErr, ivErr)
		o.Statement = fmt.Sprintf("HEADER %q: breakpoint must entail the block invariant", b.ID)
		return o
	}
	o.Statement = fmt.Sprintf("HEADER %q: breakpoint {%s} must entail block invariant {%s}",
		b.ID, describeClaims(bp.Claims, bpResolved), describeClaims(iv.Claims, ivResolved))
	o.CacheKey = digest("bp-use", b.ID, claimsKey(bp.Claims, bpResolved), claimsKey(iv.Claims, ivResolved), p.Universe.Key())
	if d, ok := cache.get(o.CacheKey); ok {
		o.Status, o.Detail, o.wasReused = StatusOK, d, true
		return o
	}
	assume, _, err := p.AssumptionState(b.ID, bp.Claims)
	if err != nil {
		o.Status, o.Detail = StatusRefuted, err.Error()
		return o
	}
	if ok, why := claimsEntailed(assume, iv.Claims, ivResolved); !ok {
		o.Status = StatusRefuted
		o.Detail = fmt.Sprintf("breakpoint does not entail the invariant: %s", why)
		return o
	}
	o.Status = StatusOK
	cache.put(o.CacheKey, "breakpoint entails invariant")
	return o
}

func evalEstablish(p *Program, e Edge, bp Breakpoint, inv map[string]Invariant, reach map[string]bool, cache *ProofCache, sub int) Obligation {
	h := p.ByID[e.To]
	o := Obligation{ID: fmt.Sprintf("bp-estab:%s", e.Key()), Kind: KindEdge, Block: e.To,
		Edge: e.Key(), Where: h.Head, order: orderKey{pos: h.Head, phase: 0, sub: 10 + sub}}
	resolved, err := p.resolveClaims(h.ID, bp.Claims)
	if err != nil {
		o.Status, o.Detail = StatusRefuted, err.Error()
		o.Statement = fmt.Sprintf("EDGE %s: breakpoint uses an unknown variable: %v", e.Key(), err)
		return o
	}
	src, exists := inv[e.From]
	if !exists || !reach[e.From] {
		o.Status = StatusBlocked
		o.Statement = fmt.Sprintf("EDGE %s: cannot establish header %q breakpoint because source block %q has no usable invariant", e.Key(), e.To, e.From)
		return o
	}
	srcResolved, err := p.resolveClaims(e.From, src.Claims)
	if err != nil {
		o.Status, o.Detail = StatusRefuted, err.Error()
		o.Statement = fmt.Sprintf("EDGE %s: source invariant uses an unknown variable: %v", e.Key(), err)
		return o
	}
	o.Statement = fmt.Sprintf("TRANSFER %s (guard %s): assume invariant of %q {%s}, execute block %q, then the result along this edge must satisfy header %q breakpoint {%s}",
		e.Key(), e.Guard, e.From, describeClaims(src.Claims, srcResolved), e.From, e.To, describeClaims(bp.Claims, resolved))
	o.CacheKey = digest("bp-estab", e.Key(), p.CodeHash[e.From], p.CodeHash[e.To],
		claimsKey(src.Claims, srcResolved), claimsKey(bp.Claims, resolved), p.Universe.Key())
	if d, ok := cache.get(o.CacheKey); ok {
		o.Status, o.Detail, o.wasReused = StatusOK, d, true
		return o
	}
	out, err := p.transferEdge(e, &src)
	if err != nil {
		o.Status, o.Detail = StatusRefuted, err.Error()
		return o
	}
	if ok, why := claimsEntailed(out, bp.Claims, resolved); !ok {
		o.Status = StatusRefuted
		o.Detail = fmt.Sprintf("result state does not entail the breakpoint: %s; result: %s", why, out.Key())
		return o
	}
	o.Status = StatusOK
	cache.put(o.CacheKey, "edge preserves breakpoint")
	return o
}

func evalEdge(p *Program, e Edge, inv map[string]Invariant, reach map[string]bool, cache *ProofCache, sub int) Obligation {
	q := p.ByID[e.To]
	o := Obligation{ID: fmt.Sprintf("edge:%s", e.Key()), Kind: KindEdge, Block: e.To,
		Edge: e.Key(), Where: q.Head, order: orderKey{pos: q.Head, phase: 1, sub: sub}}
	dst, hasDst := inv[e.To]
	src, hasSrc := inv[e.From]
	if !hasSrc || !reach[e.From] {
		o.Status = StatusBlocked
		o.Statement = fmt.Sprintf("EDGE %s: source block %q has no usable invariant, so transfer cannot be checked", e.Key(), e.From)
		return o
	}
	if !hasDst {
		o.Status = StatusOmitted
		o.Statement = fmt.Sprintf("EDGE %s: destination block %q has no invariant to conclude", e.Key(), e.To)
		return o
	}
	srcResolved, err := p.resolveClaims(e.From, src.Claims)
	if err != nil {
		o.Status, o.Detail = StatusRefuted, err.Error()
		o.Statement = fmt.Sprintf("EDGE %s: source invariant uses an unknown variable: %v", e.Key(), err)
		return o
	}
	dstResolved, err := p.resolveClaims(e.To, dst.Claims)
	if err != nil {
		o.Status, o.Detail = StatusRefuted, err.Error()
		o.Statement = fmt.Sprintf("EDGE %s: destination invariant uses an unknown variable: %v", e.Key(), err)
		return o
	}
	o.Statement = fmt.Sprintf("TRANSFER %s (guard %s): assume invariant of %q {%s}, execute block %q, then the result must satisfy invariant of %q {%s}",
		e.Key(), e.Guard, e.From, describeClaims(src.Claims, srcResolved), e.From, e.To, describeClaims(dst.Claims, dstResolved))
	o.CacheKey = digest("edge", e.Key(), p.CodeHash[e.From], p.CodeHash[e.To],
		claimsKey(src.Claims, srcResolved), claimsKey(dst.Claims, dstResolved), p.Universe.Key())
	if d, ok := cache.get(o.CacheKey); ok {
		o.Status, o.Detail, o.wasReused = StatusOK, d, true
		return o
	}
	out, err := p.transferEdge(e, &Invariant{Block: e.From, Claims: src.Claims})
	if err != nil {
		o.Status, o.Detail = StatusRefuted, err.Error()
		return o
	}
	if ok, why := claimsEntailed(out, dst.Claims, dstResolved); !ok {
		o.Status = StatusRefuted
		o.Detail = fmt.Sprintf("result state does not entail the destination invariant: %s; result: %s", why, out.Key())
		return o
	}
	o.Status = StatusOK
	cache.put(o.CacheKey, "edge preserves invariant")
	return o
}

func evalPublish(p *Program, b *Block, iv Invariant, publicClaims map[int]PublicClaim, oracle *OracleResult, cache *ProofCache) Obligation {
	insIdx := b.End - 1
	ins := p.M.Code[insIdx]
	o := Obligation{ID: fmt.Sprintf("publish:%d", insIdx), Kind: KindPublish, Block: b.ID,
		Where: insIdx, order: orderKey{pos: insIdx, phase: 2, sub: 0}}
	resolved, err := p.resolveClaims(b.ID, iv.Claims)
	if err != nil {
		o.Status, o.Detail = StatusRefuted, err.Error()
		o.Statement = fmt.Sprintf("PUBLISH instruction %d: block invariant uses an unknown variable: %v", insIdx, err)
		return o
	}
	o.Statement = fmt.Sprintf("PUBLISH instruction %d in block %q (channel %q): assuming invariant {%s}, the published signal must carry no label in restricted set %s",
		insIdx, b.ID, ins.Label, describeClaims(iv.Claims, resolved), p.Restricted)
	o.CacheKey = digest("publish", b.ID, fmt.Sprint(insIdx), p.CodeHash[b.ID], claimsKey(iv.Claims, resolved), p.Universe.Key(), p.Restricted.Key())
	if d, ok := cache.get(o.CacheKey); ok {
		o.Status, o.Detail, o.wasReused = StatusOK, d, true
		return o
	}
	run, err := p.runBlock(b.ID, iv)
	if err != nil {
		o.Status, o.Detail = StatusRefuted, err.Error()
		return o
	}
	// Independent second opinion first: if the certificate-free traversal sees
	// a restricted label here, the certificate's assumed tags were too
	// optimistic, so this is a safety violation regardless of what the
	// certificate claims. This is what turns a silent certificate into a
	// reported violation rather than a mere omission.
	if tags, ok := oracle.PublishTags[insIdx]; ok {
		if bad := intersectTags(tags, p.Restricted); len(bad) > 0 {
			o.Status = StatusRefuted
			o.Detail = fmt.Sprintf("independent traversal (no certificate) finds restricted labels %s in the published signal", strSlice(bad))
			return o
		}
	}
	bad := intersectTags(run.Publish.Value.Tags, p.Restricted)
	if len(bad) > 0 {
		o.Status = StatusRefuted
		o.Detail = fmt.Sprintf("published abstract signal carries restricted labels %s (signal: %s)", strSlice(bad), run.Publish.Value.String())
		return o
	}
	if pc, ok := publicClaims[insIdx]; ok {
		pcResolved, err := p.resolveClaims(b.ID, pc.Claims)
		if err != nil {
			o.Status, o.Detail = StatusRefuted, err.Error()
			return o
		}
		if ok, why := claimsEntailed(run.Publish.State, pc.Claims, pcResolved); !ok {
			o.Status = StatusRefuted
			o.Detail = fmt.Sprintf("the producer's public claim at instruction %d is not entailed by the state at the publish point: %s", insIdx, why)
			return o
		}
	}
	o.Status = StatusOK
	cache.put(o.CacheKey, "public signal clean")
	return o
}

// evalPrune verifies that a declared infeasible edge really is infeasible under
// the source invariant: "exactly legal" means the guard-refined state is empty.
func evalPrune(p *Program, pr Prune, inv map[string]Invariant, oracle *OracleResult, cache *ProofCache) Obligation {
	b := p.ByID[pr.From]
	e := Edge{From: pr.From, To: pr.To, Guard: pr.Guard}
	o := Obligation{ID: fmt.Sprintf("prune:%s", e.Key()), Kind: KindPrune, Block: pr.From,
		Edge: e.Key(), Where: b.Head, order: orderKey{pos: b.Head, phase: 3, sub: 0}}
	src, ok := inv[pr.From]
	if !ok {
		o.Status = StatusBlocked
		o.Statement = fmt.Sprintf("PRUNE %s: source block has no invariant, so legality cannot be checked", e.Key())
		return o
	}
	resolved, err := p.resolveClaims(pr.From, src.Claims)
	if err != nil {
		o.Status, o.Detail = StatusRefuted, err.Error()
		o.Statement = fmt.Sprintf("PRUNE %s: source invariant uses an unknown variable: %v", e.Key(), err)
		return o
	}
	o.Statement = fmt.Sprintf("PRUNE edge %s: assuming invariant of %q {%s}, the guard-refined state must be empty (the edge must be infeasible)",
		e.Key(), pr.From, describeClaims(src.Claims, resolved))
	o.CacheKey = digest("prune", e.Key(), p.CodeHash[pr.From], claimsKey(src.Claims, resolved), p.Universe.Key())
	if d, ok := cache.get(o.CacheKey); ok {
		o.Status, o.Detail, o.wasReused = StatusOK, d, true
		return o
	}
	out, err := p.transferEdge(e, &src)
	if err != nil {
		o.Status, o.Detail = StatusRefuted, err.Error()
		return o
	}
	// A prune is "exactly legal" only when the edge is infeasible on both
	// independent accounts: the certificate-refined state is empty AND the
	// certificate-free traversal never takes the edge. If either says the edge
	// can fire, pruning it hides a path and is illegal.
	if feasible, seen := oracle.EdgeFeasible[e.Key()]; seen && feasible {
		o.Status = StatusRefuted
		o.Detail = "independent traversal reaches this edge, so pruning it hides a live path (the edge is feasible for some input)"
		return o
	}
	if !out.IsBottom() {
		o.Status = StatusRefuted
		o.Detail = fmt.Sprintf("edge is feasible under the source invariant (state %s), so pruning it is illegal", out.Key())
		return o
	}
	o.Status = StatusOK
	cache.put(o.CacheKey, "edge infeasible under invariant")
	return o
}

// ---------------------------------------------------------------------------
// Program-level transfer helpers
// ---------------------------------------------------------------------------

// transferEdge assumes the given invariant at the source block, executes the
// block, and refines by the edge guard.
func (p *Program) transferEdge(e Edge, src *Invariant) (AbsState, error) {
	entry, _, err := p.AssumptionState(e.From, src.Claims)
	if err != nil {
		return AbsState{}, err
	}
	run, err := p.RunBlock(e.From, entry)
	if err != nil {
		return AbsState{}, err
	}
	out, ok := run.EdgeOut[e.Key()]
	if !ok {
		return AbsState{}, fmt.Errorf("edge %s is not produced by the source block", e.Key())
	}
	return out, nil
}

// runBlock assumes the invariant and executes the block to its terminator.
func (p *Program) runBlock(blockID string, iv Invariant) (*BlockRun, error) {
	entry, _, err := p.AssumptionState(blockID, iv.Claims)
	if err != nil {
		return nil, err
	}
	run, err := p.RunBlock(blockID, entry)
	if err != nil {
		return nil, err
	}
	if run.Publish == nil {
		return nil, fmt.Errorf("block %q is not a publish terminator", blockID)
	}
	return run, nil
}

// ---------------------------------------------------------------------------
// Helpers
// ---------------------------------------------------------------------------

func (p *Program) resolveClaims(blockID string, claims []Claim) (map[string]string, error) {
	out := map[string]string{}
	for _, c := range claims {
		q, err := p.Sc.ResolveClaim(blockID, c.Var)
		if err != nil {
			return nil, err
		}
		if prev, dup := out[c.Var]; dup && prev != q {
			return nil, fmt.Errorf("claim variable %q resolves ambiguously", c.Var)
		}
		out[c.Var] = q
	}
	return out, nil
}

// claimsEntailed checks every claim against st. The first failing claim yields
// a one-line explanation naming the variable and the offending bound/tags.
func claimsEntailed(st AbsState, claims []Claim, resolved map[string]string) (bool, string) {
	for _, c := range claims {
		q := c.Var
		if r, ok := resolved[c.Var]; ok {
			q = r
		}
		if ok, why := st.MeetsClaim(q, c); !ok {
			return false, fmt.Sprintf("variable %q: %s", q, why)
		}
	}
	return true, ""
}

func describeClaims(claims []Claim, resolved map[string]string) string {
	if len(claims) == 0 {
		return "no constraints"
	}
	parts := make([]string, 0, len(claims))
	for _, c := range claims {
		name := c.Var
		if r, ok := resolved[c.Var]; ok {
			name = r
		}
		var b strings.Builder
		b.WriteString(name)
		switch {
		case c.Lo != nil && c.Hi != nil:
			fmt.Fprintf(&b, " in [%d,%d]", *c.Lo, *c.Hi)
		case c.Lo != nil:
			fmt.Fprintf(&b, " >= %d", *c.Lo)
		case c.Hi != nil:
			fmt.Fprintf(&b, " <= %d", *c.Hi)
		}
		if c.Tags != nil {
			fmt.Fprintf(&b, " tags in {%s}", strings.Join(*c.Tags, ","))
		}
		parts = append(parts, b.String())
	}
	return strings.Join(parts, "; ")
}

func edgeExists(p *Program, from, to, guard string) bool {
	for _, e := range p.Succ[from] {
		if e.To == to && e.Guard == guard {
			return true
		}
	}
	return false
}

func reachableBlocksInOrder(p *Program, reach map[string]bool) []string {
	var out []string
	for _, id := range p.BlockOrder {
		if reach[id] {
			out = append(out, id)
		}
	}
	return out
}

// reachExcluding computes structural reachability from entry while ignoring the
// given (declared-pruned) edges.
func reachExcluding(p *Program, exclude map[string]struct{}) map[string]bool {
	seen := map[string]bool{}
	var stack []string
	stack = append(stack, p.M.Entry)
	for len(stack) > 0 {
		n := stack[len(stack)-1]
		stack = stack[:len(stack)-1]
		if seen[n] {
			continue
		}
		seen[n] = true
		for _, e := range p.Succ[n] {
			if _, skip := exclude[e.Key()]; skip {
				continue
			}
			if !seen[e.To] {
				stack = append(stack, e.To)
			}
		}
	}
	return seen
}

func intersectTags(tags, restricted TagSet) []string {
	var out []string
	for _, t := range restricted.Sorted() {
		if tags.Contains(t) {
			out = append(out, t)
		}
	}
	return out
}

func strSlice(s []string) string { return "{" + strings.Join(s, ",") + "}" }

func digest(parts ...string) string {
	h := sha256.New()
	for _, p := range parts {
		fmt.Fprintf(h, "%d:%s|", len(p), p)
	}
	return hex.EncodeToString(h.Sum(nil))[:16]
}

func reproofFrom(obs []Obligation) ReproofStats {
	st := ReproofStats{Total: len(obs)}
	for _, o := range obs {
		if o.CacheKey == "" {
			continue
		}
		st.Cacheable++
		if o.Status == StatusOK && o.wasReused {
			st.Reused++
			st.ReusedIDs = append(st.ReusedIDs, o.ID)
		} else {
			st.Reproved++
			st.ReprovedIDs = append(st.ReprovedIDs, o.ID)
		}
	}
	return st
}
