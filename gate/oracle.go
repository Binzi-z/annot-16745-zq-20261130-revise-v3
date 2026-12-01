package gate

// Independent traversal.
//
// This is a certificate-free forward abstract interpretation used by the small
// cross-check program. It deliberately does not consult any certificate: no
// invariants, no breakpoints, no pruning. It walks the control-flow graph with
// its own worklist and its own per-instruction transfer, sharing only the pure
// abstract-domain library (Interval / TagSet arithmetic).
//
// Purpose. Where the certificate checker answers "does this certificate prove
// safety?", the independent traversal answers "what do the reachable abstract
// signals actually look like?". Comparing the two is what lets the small
// program distinguish a wrong loop summary, same-named variables at different
// positions, and path pruning that is exactly legal from one that hides a real
// path.
//
// Termination. Tag sets are finite and only ever grow by union, so the tag
// component stabilises. Intervals can grow without bound around a loop, so the
// traversal widens interval bounds to infinity at loop headers. Widening is a
// sound over-approximation: it can only make a reachable set larger, never
// smaller, and it never invents a tag that is not already carried by some
// reachable path.

import (
	"fmt"
	"sort"
)

// OracleResult is what the independent traversal observed.
type OracleResult struct {
	// Entry is the final abstract entry state of each reachable block.
	Entry map[string]AbsState
	// PublishTags is the tag set of the published signal at each reachable
	// publish instruction.
	PublishTags map[int]TagSet
	// Leaks lists reachable publish instructions whose signal may carry a
	// restricted label.
	Leaks []Leak
	// EdgeFeasible records, for each syntactic edge, whether its outgoing
	// abstract state is non-empty under the traversal. This is the oracle's
	// opinion on whether pruning an edge is legal.
	EdgeFeasible map[string]bool
	// Iterations counts worklist rounds, for diagnostics.
	Iterations int
}

// RunOracle performs the certificate-free forward traversal.
func RunOracle(p *Program) *OracleResult {
	res := &OracleResult{
		Entry:        map[string]AbsState{},
		PublishTags:  map[int]TagSet{},
		EdgeFeasible: map[string]bool{},
	}
	entry := p.InputState()
	res.Entry[p.M.Entry] = entry
	work := []string{p.M.Entry}
	queued := map[string]bool{p.M.Entry: true}

	// Widening points: loop headers.
	for len(work) > 0 {
		res.Iterations++
		id := work[0]
		work = work[1:]
		queued[id] = false

		st := res.Entry[id]
		if st.IsBottom() {
			continue
		}
		out := oracleRunBlock(p, id, st)
		for _, e := range p.Succ[id] {
			next, ok := out[e.Key()]
			if !ok || next.State.IsBottom() {
				continue
			}
			next.State.Universe = p.Universe.Clone()
			if old, seen := res.Entry[e.To]; seen {
				joined := old.Join(next.State)
				if p.LoopHeader[e.To] {
					joined = oracleWiden(old, joined)
				}
				if joined.Key() == old.Key() {
					continue
				}
				res.Entry[e.To] = joined
			} else {
				res.Entry[e.To] = next.State
			}
			if !queued[e.To] {
				work = append(work, e.To)
				queued[e.To] = true
			}
		}
	}

	// Second pass: read final published signals and edge feasibility.
	for _, id := range p.BlockOrder {
		st, reachable := res.Entry[id]
		if !reachable || st.IsBottom() {
			continue
		}
		out := oracleRunBlock(p, id, st)
		for _, e := range p.Succ[id] {
			o, ok := out[e.Key()]
			res.EdgeFeasible[e.Key()] = ok && !o.State.IsBottom()
		}
		b := p.ByID[id]
		last := p.M.Code[b.End-1]
		if last.Op == OpPublish {
			if pub, ok := out[__publishKey]; ok {
				tags := pub.State.Get("$pub").Tags
				res.PublishTags[b.End-1] = tags
				if bad := intersectTags(tags, p.Restricted); len(bad) > 0 {
					res.Leaks = append(res.Leaks, Leak{
						Index:      b.End - 1,
						Block:      id,
						Channel:    last.Label,
						Restricted: bad,
					})
				}
			}
		}
	}
	sort.Slice(res.Leaks, func(i, j int) bool { return res.Leaks[i].Index < res.Leaks[j].Index })
	return res
}

const __publishKey = "\x00publish"

type oracleOut struct {
	State AbsState
}

// oracleRunBlock is an independent straight-line transfer. It intentionally
// does not reuse the checker's RunBlock.
func oracleRunBlock(p *Program, blockID string, in AbsState) map[string]oracleOut {
	out := map[string]oracleOut{}
	st := in.Clone()
	b := p.ByID[blockID]
	for i := b.Head; i < b.End; i++ {
		ins := p.M.Code[i]
		switch ins.Op {
		case OpAssign, OpTag:
			q := oracleResolve(p, blockID, ins.Dest)
			v := oracleEval(p, blockID, ins.Expr, st)
			if ins.Op == OpTag {
				v.Tags = v.Tags.Union(SingletonTagSet(ins.Mark))
			}
			st.Set(q, v)
		case OpBranch:
			for _, e := range p.Succ[blockID] {
				ref := oracleRefine(p, blockID, e.Guard, st)
				out[e.Key()] = oracleOut{State: ref}
			}
		case OpPublish:
			v := oracleEval(p, blockID, ins.Expr, st)
			ps := st.Clone()
			ps.Set("$pub", v)
			out[__publishKey] = oracleOut{State: ps}
		}
	}
	return out
}

func oracleResolve(p *Program, blockID, name string) string {
	q, err := p.Sc.Resolve(blockID, name)
	if err != nil {
		// The manifest was validated before traversal, so this cannot happen.
		panic(fmt.Sprintf("oracle: unresolvable name %q in %q: %v", name, blockID, err))
	}
	return q
}

func oracleEval(p *Program, blockID string, e *Expr, st AbsState) AbsVal {
	switch e.Kind {
	case "const":
		return ConstVal(e.Int)
	case "var":
		return st.Get(oracleResolve(p, blockID, e.Var))
	case "add", "sub", "mul", "join", "max", "min":
		a := oracleEval(p, blockID, &e.Args[0], st)
		bb := oracleEval(p, blockID, &e.Args[1], st)
		tags := a.Tags.Union(bb.Tags)
		var iv Interval
		switch e.Kind {
		case "add":
			iv = oracleAdd(a.Interval, bb.Interval)
		case "sub":
			iv = oracleSub(a.Interval, bb.Interval)
		case "mul":
			iv = oracleMul(a.Interval, bb.Interval)
		case "join":
			iv = a.Interval.Hull(bb.Interval)
		case "max":
			iv = a.Interval.Max(bb.Interval)
		case "min":
			iv = a.Interval.Min(bb.Interval)
		}
		return AbsVal{Interval: iv, Tags: tags}
	}
	panic("oracle: unknown expr kind " + e.Kind)
}

// The oracle re-implements arithmetic on its own so a bug in the checker's
// transfer cannot be masked by sharing it.
func oracleAdd(a, b Interval) Interval {
	if a.IsEmpty() || b.IsEmpty() {
		return EmptyInterval()
	}
	out := Interval{}
	if a.HasLo && b.HasLo {
		out.HasLo, out.Lo = true, a.Lo+b.Lo
	}
	if a.HasHi && b.HasHi {
		out.HasHi, out.Hi = true, a.Hi+b.Hi
	}
	return out
}

func oracleSub(a, b Interval) Interval {
	if a.IsEmpty() || b.IsEmpty() {
		return EmptyInterval()
	}
	out := Interval{}
	if a.HasLo && b.HasHi {
		out.HasLo, out.Lo = true, a.Lo-b.Hi
	}
	if a.HasHi && b.HasLo {
		out.HasHi, out.Hi = true, a.Hi-b.Lo
	}
	return out
}

func oracleMul(a, b Interval) Interval {
	if a.IsEmpty() || b.IsEmpty() {
		return EmptyInterval()
	}
	// Only the singleton case is exact; otherwise Top, matching the checker's
	// sound policy without copying its code.
	scale := func(iv Interval, c int64) Interval {
		if c == 0 {
			return PointInterval(0)
		}
		out := Interval{}
		if c > 0 {
			if iv.HasLo {
				out.HasLo, out.Lo = true, iv.Lo*c
			}
			if iv.HasHi {
				out.HasHi, out.Hi = true, iv.Hi*c
			}
		} else {
			if iv.HasHi {
				out.HasLo, out.Lo = true, iv.Hi*c
			}
			if iv.HasLo {
				out.HasHi, out.Hi = true, iv.Lo*c
			}
		}
		return out
	}
	if a.HasLo && a.HasHi && a.Lo == a.Hi {
		return scale(b, a.Lo)
	}
	if b.HasLo && b.HasHi && b.Lo == b.Hi {
		return scale(a, b.Lo)
	}
	return TopInterval()
}

func oracleRefine(p *Program, blockID, guard string, st AbsState) AbsState {
	b := p.ByID[blockID]
	ins := p.M.Code[b.End-1]
	if ins.Op != OpBranch || ins.Cond == nil {
		return st
	}
	q := oracleResolve(p, blockID, ins.Cond.Var)
	op, k := ins.Cond.Op, ins.Cond.Int
	if guard != "true" {
		op = negateOp(op)
	}
	out := st.Clone()
	v := out.Get(q)
	switch op {
	case "<":
		v.Interval = v.Interval.RefineLT(k)
	case "<=":
		v.Interval = v.Interval.RefineLE(k)
	case ">":
		v.Interval = v.Interval.RefineGT(k)
	case ">=":
		v.Interval = v.Interval.RefineGE(k)
	case "==":
		v.Interval = v.Interval.RefineEQ(k)
	case "!=":
		v.Interval = v.Interval.RefineNE(k)
	}
	out.Set(q, v)
	return out
}

func oracleWiden(old, joined AbsState) AbsState {
	out := joined.Clone()
	for name, nv := range joined.Vals {
		ov, ok := old.Vals[name]
		if !ok {
			continue
		}
		w := nv
		if nv.Interval.HasLo && (!ov.Interval.HasLo || nv.Interval.Lo < ov.Interval.Lo) {
			w.Interval.HasLo = false
		}
		if nv.Interval.HasHi && (!ov.Interval.HasHi || nv.Interval.Hi > ov.Interval.Hi) {
			w.Interval.HasHi = false
		}
		w.Tags = ov.Tags.Union(nv.Tags)
		out.Vals[name] = w
	}
	return out
}
