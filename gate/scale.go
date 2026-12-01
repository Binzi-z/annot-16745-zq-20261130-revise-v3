package gate

// Scale example and reproof measurement.
//
// The scale program is a chain of identical handler subprocedures, each its own
// procedure with its own locals "i" and "t". Every handler uses the *same local
// names* at different positions; nothing ties handler k's "i" to handler j's
// "i". This is the same-named-variable-at-different-positions scenario at
// scale.
//
// Each handler is a small counted loop:
//
//   i := 0
// H: if i < bound goto B else goto E
// B: t := tag(mark)(i); i := i + 1; goto H
// E: <continue to next handler, or publish a clean signal>
//
// The manifest is safe unless LeakHandler selects a handler whose tag label is
// the restricted label. The certificate is complete unless
// OmitInvariantHandler removes one handler's loop summary.
//
// ReproofAfterCorrection replays a corrected certificate against a cache warmed
// by an earlier certificate and reports how many obligations were reused versus
// actually re-proved.

import "fmt"

// ScaleSpec controls the generated program. The optional knobs use pointers so
// that "unset" (nil) is distinct from the index zero.
type ScaleSpec struct {
	// Handlers is the number of shared subprocedures. Each handler is a small
	// counted loop that tags a value, loops, then folds the tag into a shared
	// accumulator that is published at the end.
	Handlers int
	// Bound is the loop bound each handler counts up to.
	Bound int64
	// LeakHandler, if non-nil, tags that handler's value with the restricted
	// label, producing a genuine violation at the final publish.
	LeakHandler *int
	// OmitInvariantHandler, if non-nil, leaves that handler's blocks out of the
	// (otherwise correct) certificate, producing a certificate omission.
	OmitInvariantHandler *int
	// RestrictLabel is the restricted label used throughout.
	RestrictLabel string
}

// ScaleProgram builds the manifest and a *correct* certificate for the given
// spec. When LeakHandler >= 0 the manifest itself is unsafe; when
// OmitInvariantHandler >= 0 the certificate is incomplete.
func ScaleProgram(spec ScaleSpec) (*Manifest, *Certificate) {
	if spec.Handlers <= 0 {
		spec.Handlers = 1
	}
	if spec.Bound <= 0 {
		spec.Bound = 8
	}
	if spec.RestrictLabel == "" {
		spec.RestrictLabel = "secret"
	}
	pb := NewProg()
	pb.Globals("limit", "acc")
	pb.Restricted(spec.RestrictLabel)
	pb.Input(InputSpec{Var: "limit", Lo: IntPtr(spec.Bound), Hi: IntPtr(spec.Bound), Tags: StrSlicePtr()})
	// acc starts clean, so a handler that never tags it with a restricted label
	// keeps the final published signal clean.
	pb.Input(InputSpec{Var: "acc", Tags: StrSlicePtr()})
	pb.Entry("dispatch")

	// The dispatch block belongs to its own procedure; it branches to the first
	// handler.
	pb.Proc("dispatch")
	pb.Block("dispatch", "dispatch")
	pb.Branch(Eq("limit", spec.Bound), handlerID(0), handlerID(0))

	for h := 0; h < spec.Handlers; h++ {
		id := handlerID(h)
		proc := id
		header := "H" + id
		body := "B" + id
		exit := "E" + id
		pb.Proc(proc, "i", "t")

		pb.Block(proc, id)
		pb.Assign("i", Const(0))
		pb.Assign("t", Const(0)) // t starts clean and bounded
		pb.Branch(Lt("i", spec.Bound), header, header)

		pb.Block(proc, header)
		pb.Branch(Lt("i", spec.Bound), body, exit)

		pb.Block(proc, body)
		mark := "public"
		if spec.LeakHandler != nil && h == *spec.LeakHandler {
			mark = spec.RestrictLabel
		}
		pb.Tag("t", mark, Var("i"))
		pb.Assign("i", Add(Var("i"), Const(1)))
		pb.Branch(Eq("i", -1), header, header)

		pb.Block(proc, exit)
		// Accumulate this handler's tag into the shared global. A restricted
		// tag here flows through acc to the final publish.
		pb.Assign("acc", Join(Var("acc"), Var("t")))
		if h+1 < spec.Handlers {
			pb.Branch(Eq("limit", -1), handlerID(h+1), handlerID(h+1))
		} else {
			pb.Publish("out", Var("acc"))
		}
	}

	m := pb.Manifest()
	p, err := LoadProgram(m)
	if err != nil {
		panic(fmt.Sprintf("scale generator produced an invalid manifest: %v", err))
	}
	cert := buildScaleCertificate(p, spec)
	return m, cert
}

func handlerID(h int) string { return fmt.Sprintf("handler%d", h) }

// buildScaleCertificate derives block invariants and breakpoints from the
// certificate-free oracle, then applies the test knobs. Deriving from the
// oracle is legitimate for building test inputs; the checker never trusts the
// certificate.
func buildScaleCertificate(p *Program, spec ScaleSpec) *Certificate {
	oracle := RunOracle(p)
	var cert Certificate
	for _, id := range p.BlockOrder {
		st, ok := oracle.Entry[id]
		if !ok || st.IsBottom() {
			continue
		}
		if spec.OmitInvariantHandler != nil && handlerOf(id) == *spec.OmitInvariantHandler {
			continue // deliberate omission: no invariant for any block of this handler
		}
		claims := claimsFromState(p, id, st)
		if p.LoopHeader[id] {
			b := p.ByID[id]
			cert.Breakpoints = append(cert.Breakpoints, Breakpoint{Header: id, At: b.Head, Claims: claims})
		}
		cert.Invariants = append(cert.Invariants, Invariant{Block: id, At: p.ByID[id].Head, Claims: claims})
	}
	return &cert
}

// handlerOf maps a generated block id ("handlerN", "HhandlerN", "BhandlerN",
// "EhandlerN") to N, or -1 for blocks not owned by a handler. Generated block
// names use exactly one structural prefix character.
func handlerOf(blockID string) int {
	s := blockID
	if len(s) > 0 && (s[0] == 'H' || s[0] == 'B' || s[0] == 'E') {
		s = s[1:]
	}
	var n int
	if _, err := fmt.Sscanf(s, "handler%d", &n); err != nil {
		return -1
	}
	if handlerID(n) != s {
		return -1
	}
	return n
}

// claimsFromState turns an abstract state into independently reviewable claims
// over the variables a block actually reads. It omits unbounded sides and
// unknown-tag variables it cannot pin down, but keeps exact bounds and clean
// tag facts.
func claimsFromState(p *Program, blockID string, st AbsState) []Claim {
	var claims []Claim
	type named struct{ src, qual string }
	var names []named
	for _, g := range p.Globals {
		names = append(names, named{g, g})
	}
	procID := p.Sc.ProcOf(blockID)
	for l := range p.Sc.Procs[procID] {
		names = append(names, named{l, QualifiedVar(procID, l)})
	}
	for i := 0; i < len(names); i++ {
		for j := i + 1; j < len(names); j++ {
			if names[j].src < names[i].src {
				names[i], names[j] = names[j], names[i]
			}
		}
	}
	for _, n := range names {
		v, ok := st.Vals[n.qual]
		if !ok || v.Interval.IsEmpty() {
			continue
		}
		c := Claim{Var: n.src}
		hasBound := false
		if v.Interval.HasLo {
			c.Lo = IntPtr(v.Interval.Lo)
			hasBound = true
		}
		if v.Interval.HasHi {
			c.Hi = IntPtr(v.Interval.Hi)
			hasBound = true
		}
		// Tags are listed only when exactly a small finite set; otherwise the
		// claim stays silent about tags (unknown provenance).
		if v.Tags.Len() == 0 {
			c.Tags = StrSlicePtr()
		} else if v.Tags.Len() <= 4 {
			c.Tags = StrSlicePtr(v.Tags.Sorted()...)
		}
		if hasBound || c.Tags != nil {
			claims = append(claims, c)
		}
	}
	return claims
}

// ReproofAfterCorrection measures how many obligations are genuinely re-proved
// when moving from certA to certB. It replays certA with a fresh cache to
// populate successes, then checks certB against the same cache and reports the
// reuse split. Only successful conclusions enter the cache, so a node that
// failed (or was absent) under certA is always re-proved under certB.
func ReproofAfterCorrection(p *Program, certA, certB *Certificate) (*Result, ReproofStats) {
	cache := NewProofCache()
	Check(p, certA, cache) // populate successes (result intentionally ignored)
	resB := Check(p, certB, cache)
	return resB, resB.Reproof
}

// IndependentReport summarises the oracle's view, for the small program's
// cross-check output.
type IndependentReport struct {
	Leaks      []Leak           `json:"leaks"`
	Publish    map[int][]string `json:"publish_tags"`
	EdgeLive   map[string]bool  `json:"edge_live"`
	Iterations int              `json:"iterations"`
}

func OracleReport(p *Program) IndependentReport {
	o := RunOracle(p)
	rep := IndependentReport{
		Leaks:      o.Leaks,
		Publish:    map[int][]string{},
		EdgeLive:   o.EdgeFeasible,
		Iterations: o.Iterations,
	}
	for idx, tags := range o.PublishTags {
		rep.Publish[idx] = tags.Sorted()
	}
	if rep.Leaks == nil {
		rep.Leaks = []Leak{}
	}
	return rep
}
