package gate

// Program: manifest validation, scope resolution, control-flow graph and the
// abstract transfer function.
//
// Scoping note. Locals are per procedure. Two procedures may each declare a
// local "i"; they are distinct variables named "P1.i" and "P2.i". A global "i"
// is yet a third variable. Inside a block a bare name resolves to the block's
// procedure local if one exists, otherwise to the global. A qualified spelling
// "P.i" names P's local and is only legal in a block of procedure P. Because
// identifiers may not contain '.', this encoding is unambiguous and the checker
// never conflates same-named variables at different positions.

import (
	"crypto/sha256"
	"encoding/hex"
	"fmt"
	"sort"
	"strings"
)

// Edge is one control-flow edge. Guard is "true" or "false" (the branch
// condition value taken to traverse the edge).
type Edge struct {
	From  string
	To    string
	Guard string
}

func (e Edge) Key() string { return e.From + "->" + e.To + ":" + e.Guard }

// Scope resolves source names to qualified variable identities.
type Scope struct {
	Globals   map[string]struct{}
	Procs     map[string]map[string]struct{} // proc id -> local names
	BlockProc map[string]string              // block id -> proc id
}

func (sc *Scope) isGlobal(name string) bool {
	_, ok := sc.Globals[name]
	return ok
}

func (sc *Scope) isLocal(procID, name string) bool {
	m, ok := sc.Procs[procID]
	if !ok {
		return false
	}
	_, ok = m[name]
	return ok
}

// ProcOf returns the procedure that owns a block.
func (sc *Scope) ProcOf(blockID string) string { return sc.BlockProc[blockID] }

// Resolve resolves a source name as seen from a block. A qualified spelling
// "P.local" is only meaningful inside a block of P; a local of another
// procedure is a different variable and cannot be named from here, which keeps
// same-named variables at different positions distinct.
func (sc *Scope) Resolve(blockID, name string) (string, error) {
	procID := sc.BlockProc[blockID]
	if p, local, ok := splitQualified(name); ok {
		if p != procID {
			return "", fmt.Errorf("variable %q refers to a local of procedure %q from procedure %q", name, p, procID)
		}
		if sc.isLocal(p, local) {
			return name, nil
		}
		return "", fmt.Errorf("procedure %q has no local %q", p, local)
	}
	if sc.isLocal(procID, name) {
		return QualifiedVar(procID, name), nil
	}
	if sc.isGlobal(name) {
		return name, nil
	}
	return "", fmt.Errorf("unknown variable %q in block %q (procedure %q)", name, blockID, procID)
}

// ResolveClaim resolves a name in a claim attached to blockID. Claims may only
// speak about globals or the locals of the block's own procedure.
func (sc *Scope) ResolveClaim(blockID, name string) (string, error) {
	return sc.Resolve(blockID, name)
}

func splitQualified(name string) (block, local string, ok bool) {
	i := strings.IndexByte(name, '.')
	if i < 0 {
		return "", "", false
	}
	return name[:i], name[i+1:], true
}

// Program is a validated manifest plus derived structures.
type Program struct {
	M          *Manifest
	Sc         *Scope
	Universe   TagSet // every label provenance can carry
	Restricted TagSet
	Owner      []string // instruction index -> block id
	ByID       map[string]*Block
	BlockOrder []string // block ids in head order
	Succ       map[string][]Edge
	Pred       map[string][]Edge
	LoopHeader map[string]bool
	CodeHash   map[string]string
	Globals    []string // qualified global names, sorted
}

// LoadProgram validates a manifest and derives the CFG. All returned errors are
// manifest errors: they mean the program itself is not well formed, which is
// distinct from certificate omission or a safety violation.
func LoadProgram(m *Manifest) (*Program, error) {
	p := &Program{
		M: m,
		Sc: &Scope{
			Globals:   map[string]struct{}{},
			Procs:     map[string]map[string]struct{}{},
			BlockProc: map[string]string{},
		},
		ByID:       map[string]*Block{},
		Succ:       map[string][]Edge{},
		Pred:       map[string][]Edge{},
		LoopHeader: map[string]bool{},
		CodeHash:   map[string]string{},
	}
	// Variables.
	for _, v := range m.Vars {
		if err := checkIdent(v, false); err != nil {
			return nil, fmt.Errorf("global %q: %w", v, err)
		}
		if _, dup := p.Sc.Globals[v]; dup {
			return nil, fmt.Errorf("duplicate global %q", v)
		}
		p.Sc.Globals[v] = struct{}{}
		p.Globals = append(p.Globals, v)
	}
	sort.Strings(p.Globals)

	// Procedures and their locals.
	for _, pr := range m.Procs {
		if err := checkIdent(pr.ID, false); err != nil {
			return nil, fmt.Errorf("procedure id %q: %w", pr.ID, err)
		}
		if _, dup := p.Sc.Procs[pr.ID]; dup {
			return nil, fmt.Errorf("duplicate procedure id %q", pr.ID)
		}
		p.Sc.Procs[pr.ID] = map[string]struct{}{}
		for _, l := range pr.Locals {
			if err := checkIdent(l, false); err != nil {
				return nil, fmt.Errorf("procedure %q local %q: %w", pr.ID, l, err)
			}
			if _, dup := p.Sc.Procs[pr.ID][l]; dup {
				return nil, fmt.Errorf("procedure %q: duplicate local %q", pr.ID, l)
			}
			if p.Sc.isGlobal(l) {
				return nil, fmt.Errorf("procedure %q: local %q shadows a global of the same name", pr.ID, l)
			}
			p.Sc.Procs[pr.ID][l] = struct{}{}
		}
	}
	if len(m.Procs) == 0 {
		return nil, fmt.Errorf("manifest has no procedures")
	}

	// Blocks: unique ids, dense contiguous instruction partition in head order.
	if len(m.Blocks) == 0 {
		return nil, fmt.Errorf("manifest has no blocks")
	}
	cursor := 0
	for i := range m.Blocks {
		b := &m.Blocks[i]
		if err := checkIdent(b.ID, false); err != nil {
			return nil, fmt.Errorf("block id %q: %w", b.ID, err)
		}
		if _, dup := p.ByID[b.ID]; dup {
			return nil, fmt.Errorf("duplicate block id %q", b.ID)
		}
		if _, ok := p.Sc.Procs[b.Proc]; !ok {
			return nil, fmt.Errorf("block %q: unknown procedure %q", b.ID, b.Proc)
		}
		if b.Head != cursor {
			return nil, fmt.Errorf("block %q: head %d, want %d (blocks must tile the code)", b.ID, b.Head, cursor)
		}
		if b.End <= b.Head {
			return nil, fmt.Errorf("block %q: empty range [%d,%d)", b.ID, b.Head, b.End)
		}
		if b.End > len(m.Code) {
			return nil, fmt.Errorf("block %q: end %d exceeds code length %d", b.ID, b.End, len(m.Code))
		}
		p.ByID[b.ID] = b
		p.Sc.BlockProc[b.ID] = b.Proc
		p.BlockOrder = append(p.BlockOrder, b.ID)
		cursor = b.End
	}
	if cursor != len(m.Code) {
		return nil, fmt.Errorf("blocks cover %d instructions but code has %d", cursor, len(m.Code))
	}
	if _, ok := p.ByID[m.Entry]; !ok {
		return nil, fmt.Errorf("entry block %q does not exist", m.Entry)
	}

	// Instruction ownership and local shape.
	p.Owner = make([]string, len(m.Code))
	for _, id := range p.BlockOrder {
		b := p.ByID[id]
		for i := b.Head; i < b.End; i++ {
			p.Owner[i] = id
		}
		lastIdx := b.End - 1
		for i := b.Head; i < b.End; i++ {
			ins := m.Code[i]
			if err := p.validateInstruction(id, i, ins); err != nil {
				return nil, err
			}
			isTerminator := ins.Op == OpBranch || ins.Op == OpPublish
			if i < lastIdx && isTerminator {
				return nil, fmt.Errorf("block %q: terminator at %d is not the last instruction (%d)", id, i, lastIdx)
			}
			if i == lastIdx && !isTerminator {
				return nil, fmt.Errorf("block %q: last instruction (%d) must be branch or publish", id, i)
			}
		}
		p.CodeHash[id] = hashBlock(m.Code[b.Head:b.End])
	}

	// Tag universe.
	u := map[string]struct{}{}
	for _, r := range m.Restricted {
		if err := checkIdent(r, true); err != nil {
			return nil, fmt.Errorf("restricted label %q: %w", r, err)
		}
		u[r] = struct{}{}
	}
	p.Restricted = TagSetOf(m.Restricted)
	for _, ins := range m.Code {
		if ins.Op == OpTag && ins.Mark != "" {
			if err := checkIdent(ins.Mark, true); err != nil {
				return nil, fmt.Errorf("tag label %q: %w", ins.Mark, err)
			}
			u[ins.Mark] = struct{}{}
		}
	}
	for _, in := range m.Inputs {
		if in.Tags != nil {
			for _, t := range *in.Tags {
				u[t] = struct{}{}
			}
		}
	}
	labels := make([]string, 0, len(u))
	for l := range u {
		labels = append(labels, l)
	}
	sort.Strings(labels)
	p.Universe = TagSetOf(labels)

	// Validate inputs reference globals.
	inSeen := map[string]struct{}{}
	for _, in := range m.Inputs {
		if err := checkIdent(in.Var, false); err != nil {
			return nil, fmt.Errorf("input %q: %w", in.Var, err)
		}
		if !p.Sc.isGlobal(in.Var) {
			return nil, fmt.Errorf("input %q is not a declared global", in.Var)
		}
		if _, dup := inSeen[in.Var]; dup {
			return nil, fmt.Errorf("input %q is declared more than once", in.Var)
		}
		inSeen[in.Var] = struct{}{}
		// An input with lo > hi denotes the empty set of values; a program whose
		// permitted inputs are empty would make every safety property vacuously
		// true, which is not a meaningful certificate for a build gate.
		if in.Lo != nil && in.Hi != nil && *in.Lo > *in.Hi {
			return nil, fmt.Errorf("input %q has an empty range [%d,%d]", in.Var, *in.Lo, *in.Hi)
		}
	}

	// CFG.
	for _, id := range p.BlockOrder {
		b := p.ByID[id]
		ins := m.Code[b.End-1]
		switch ins.Op {
		case OpBranch:
			for _, guard := range []string{"true", "false"} {
				to := ins.Target
				if guard == "false" {
					to = ins.Else
				}
				if to == "" {
					continue // halt on that side
				}
				e := Edge{From: id, To: to, Guard: guard}
				p.Succ[id] = append(p.Succ[id], e)
				p.Pred[to] = append(p.Pred[to], e)
			}
		case OpPublish:
			// no successor: the block halts after publishing
		}
	}
	// Loop headers by dominance: a block is a loop header iff some edge enters
	// it from a block it dominates (a back edge in the standard sense), or it
	// has a self-loop. This is precise where "some path returns to it" is not:
	// a diamond join reachable from itself through a sibling would be wrongly
	// called a loop by reachability alone.
	// A block H is a loop header iff an edge n -> H exists where H dominates n
	// (a standard back edge), or n == H (a self-loop). This is precise: a join
	// block reachable from itself through a sibling is not a header.
	dom := p.dominators()
	reach := p.computeReachability(nil)
	for _, n := range p.BlockOrder {
		for _, e := range p.Succ[n] {
			h := e.To
			if e.From == h {
				p.LoopHeader[h] = true
				continue
			}
			if reach[n] && dom[e.From][h] {
				p.LoopHeader[h] = true
			}
		}
	}
	return p, nil
}

// dominators computes the dominator sets over structural reachability from the
// entry block. Unreachable blocks have empty dominator sets.
func (p *Program) dominators() map[string]map[string]bool {
	reach := p.computeReachability(nil)
	all := map[string]bool{}
	for id := range reach {
		all[id] = true
	}
	dom := map[string]map[string]bool{}
	for id := range all {
		set := map[string]bool{}
		for other := range all {
			set[other] = true
		}
		dom[id] = set
	}
	if _, ok := dom[p.M.Entry]; ok {
		dom[p.M.Entry] = map[string]bool{p.M.Entry: true}
	}
	changed := true
	for changed {
		changed = false
		for _, id := range p.BlockOrder {
			if !reach[id] || id == p.M.Entry {
				continue
			}
			var newSet map[string]bool
			for _, e := range p.Pred[id] {
				if !reach[e.From] {
					continue
				}
				if newSet == nil {
					newSet = cloneSet(dom[e.From])
					continue
				}
				intersect(newSet, dom[e.From])
			}
			if newSet == nil {
				continue // entry only; unreachable otherwise
			}
			newSet[id] = true
			if !setEqual(newSet, dom[id]) {
				dom[id] = newSet
				changed = true
			}
		}
	}
	return dom
}

func cloneSet(m map[string]bool) map[string]bool {
	out := make(map[string]bool, len(m))
	for k, v := range m {
		out[k] = v
	}
	return out
}

func intersect(a, b map[string]bool) {
	for k := range a {
		if !b[k] {
			delete(a, k)
		}
	}
}

func setEqual(a, b map[string]bool) bool {
	if len(a) != len(b) {
		return false
	}
	for k := range a {
		if !b[k] {
			return false
		}
	}
	return true
}

func (p *Program) validateInstruction(blockID string, idx int, ins Instruction) error {
	switch ins.Op {
	case OpAssign, OpTag:
		if ins.Dest == "" {
			return fmt.Errorf("instruction %d: %s needs dest", idx, ins.Op)
		}
		if _, err := p.Sc.Resolve(blockID, ins.Dest); err != nil {
			return fmt.Errorf("instruction %d (dest): %w", idx, err)
		}
		if ins.Expr == nil {
			return fmt.Errorf("instruction %d: %s needs expr", idx, ins.Op)
		}
		if _, err := p.exprVars(blockID, ins.Expr); err != nil {
			return fmt.Errorf("instruction %d: %w", idx, err)
		}
		if ins.Op == OpTag && ins.Mark == "" {
			return fmt.Errorf("instruction %d: tag needs mark", idx)
		}
		if ins.Op == OpAssign && ins.Mark != "" {
			return fmt.Errorf("instruction %d: assign must not carry mark", idx)
		}
	case OpBranch:
		if ins.Cond == nil {
			return fmt.Errorf("instruction %d: branch needs cond", idx)
		}
		if _, err := p.Sc.Resolve(blockID, ins.Cond.Var); err != nil {
			return fmt.Errorf("instruction %d (cond): %w", idx, err)
		}
		switch ins.Cond.Op {
		case "<", "<=", ">", ">=", "==", "!=":
		default:
			return fmt.Errorf("instruction %d: unknown cond op %q", idx, ins.Cond.Op)
		}
		for _, to := range []string{ins.Target, ins.Else} {
			if to == "" {
				continue
			}
			if _, ok := p.ByID[to]; !ok {
				return fmt.Errorf("instruction %d: branch target %q does not exist", idx, to)
			}
		}
		if ins.Target == "" {
			return fmt.Errorf("instruction %d: branch needs target", idx)
		}
		if ins.Dest != "" || ins.Mark != "" || ins.Label != "" {
			return fmt.Errorf("instruction %d: branch must not carry dest/mark/label", idx)
		}
	case OpPublish:
		if ins.Expr == nil {
			return fmt.Errorf("instruction %d: publish needs expr", idx)
		}
		if _, err := p.exprVars(blockID, ins.Expr); err != nil {
			return fmt.Errorf("instruction %d: %w", idx, err)
		}
		if ins.Label == "" {
			return fmt.Errorf("instruction %d: publish needs label", idx)
		}
		if err := checkIdent(ins.Label, true); err != nil {
			return fmt.Errorf("instruction %d: publish label: %w", idx, err)
		}
		if ins.Dest != "" || ins.Mark != "" || ins.Cond != nil {
			return fmt.Errorf("instruction %d: publish must not carry dest/mark/cond", idx)
		}
	default:
		return fmt.Errorf("instruction %d: unknown op %q", idx, ins.Op)
	}
	return nil
}

func (p *Program) exprVars(blockID string, e *Expr) ([]string, error) {
	switch e.Kind {
	case "const":
		if len(e.Args) != 0 {
			return nil, fmt.Errorf("const takes no args")
		}
		return nil, nil
	case "var":
		if len(e.Args) != 0 || e.Var == "" {
			return nil, fmt.Errorf("var needs var and no args")
		}
		q, err := p.Sc.Resolve(blockID, e.Var)
		if err != nil {
			return nil, err
		}
		return []string{q}, nil
	case "add", "sub", "mul", "join", "max", "min":
		if len(e.Args) != 2 {
			return nil, fmt.Errorf("%s needs exactly 2 args", e.Kind)
		}
		var out []string
		for i := range e.Args {
			vs, err := p.exprVars(blockID, &e.Args[i])
			if err != nil {
				return nil, err
			}
			out = append(out, vs...)
		}
		return out, nil
	default:
		return nil, fmt.Errorf("unknown expr kind %q", e.Kind)
	}
}

// EvalExpr evaluates an expression to an abstract value.
func (p *Program) EvalExpr(blockID string, e *Expr, st AbsState) (AbsVal, error) {
	switch e.Kind {
	case "const":
		return ConstVal(e.Int), nil
	case "var":
		q, err := p.Sc.Resolve(blockID, e.Var)
		if err != nil {
			return AbsVal{}, err
		}
		return st.Get(q), nil
	case "add", "sub", "mul", "join", "max", "min":
		a, err := p.EvalExpr(blockID, &e.Args[0], st)
		if err != nil {
			return AbsVal{}, err
		}
		b, err := p.EvalExpr(blockID, &e.Args[1], st)
		if err != nil {
			return AbsVal{}, err
		}
		tags := a.Tags.Union(b.Tags)
		var iv Interval
		switch e.Kind {
		case "add":
			iv = a.Interval.Add(b.Interval)
		case "sub":
			iv = a.Interval.Sub(b.Interval)
		case "mul":
			iv = a.Interval.Mul(b.Interval)
		case "join":
			iv = a.Interval.Hull(b.Interval)
		case "max":
			iv = a.Interval.Max(b.Interval)
		case "min":
			iv = a.Interval.Min(b.Interval)
		}
		return AbsVal{Interval: iv, Tags: tags}, nil
	default:
		return AbsVal{}, fmt.Errorf("unknown expr kind %q", e.Kind)
	}
}

// RefineEdge applies the branch condition of block's terminator to the state
// for the given guard, returning the refined state.
func (p *Program) RefineEdge(blockID string, guard string, st AbsState) (AbsState, error) {
	b := p.ByID[blockID]
	ins := p.M.Code[b.End-1]
	if ins.Op != OpBranch || ins.Cond == nil {
		return st, nil
	}
	q, err := p.Sc.Resolve(blockID, ins.Cond.Var)
	if err != nil {
		return AbsState{}, err
	}
	out := st.Clone()
	v := out.Get(q)
	cond := *ins.Cond
	forTrue := guard == "true"
	if !forTrue {
		cond = Cond{Var: cond.Var, Op: negateOp(cond.Op), Int: cond.Int}
	}
	switch cond.Op {
	case "<":
		v.Interval = v.Interval.RefineLT(cond.Int)
	case "<=":
		v.Interval = v.Interval.RefineLE(cond.Int)
	case ">":
		v.Interval = v.Interval.RefineGT(cond.Int)
	case ">=":
		v.Interval = v.Interval.RefineGE(cond.Int)
	case "==":
		v.Interval = v.Interval.RefineEQ(cond.Int)
	case "!=":
		v.Interval = v.Interval.RefineNE(cond.Int)
	}
	out.Set(q, v)
	return out, nil
}

func negateOp(op string) string {
	switch op {
	case "<":
		return ">="
	case "<=":
		return ">"
	case ">":
		return "<="
	case ">=":
		return "<"
	case "==":
		return "!="
	case "!=":
		return "=="
	}
	return op
}

// SimulateBlock transfers an entry state through a block, returning the refined
// state on each outgoing edge and the published expressions (if the block
// terminates in a publish). It does not consult the certificate.
type BlockRun struct {
	BlockID string
	Entry   AbsState
	EdgeOut map[string]AbsState // edge key -> state leaving it
	Publish *PublishSite
}

type PublishSite struct {
	Index int
	Label string
	Value AbsVal
	// State is the abstract state at the publish point (after all earlier
	// assignments in the block), which is what a public claim must be checked
	// against.
	State AbsState
}

// RunBlock simulates the straight-line body of a block from an entry state.
func (p *Program) RunBlock(blockID string, entry AbsState) (*BlockRun, error) {
	b := p.ByID[blockID]
	st := entry.Clone()
	run := &BlockRun{BlockID: blockID, Entry: entry, EdgeOut: map[string]AbsState{}}
	for i := b.Head; i < b.End; i++ {
		ins := p.M.Code[i]
		switch ins.Op {
		case OpAssign:
			q, err := p.Sc.Resolve(blockID, ins.Dest)
			if err != nil {
				return nil, err
			}
			v, err := p.EvalExpr(blockID, ins.Expr, st)
			if err != nil {
				return nil, err
			}
			st.Set(q, v)
		case OpTag:
			q, err := p.Sc.Resolve(blockID, ins.Dest)
			if err != nil {
				return nil, err
			}
			v, err := p.EvalExpr(blockID, ins.Expr, st)
			if err != nil {
				return nil, err
			}
			v.Tags = v.Tags.Union(SingletonTagSet(ins.Mark))
			st.Set(q, v)
		case OpPublish:
			v, err := p.EvalExpr(blockID, ins.Expr, st)
			if err != nil {
				return nil, err
			}
			run.Publish = &PublishSite{Index: i, Label: ins.Label, Value: v, State: st.Clone()}
		case OpBranch:
			for _, e := range p.Succ[blockID] {
				ref, err := p.RefineEdge(blockID, e.Guard, st)
				if err != nil {
					return nil, err
				}
				run.EdgeOut[e.Key()] = ref
			}
		}
	}
	return run, nil
}

// InputState builds the abstract entry state from the declared inputs. Every
// variable not mentioned is Top (all integers, provenance unknown -> the full
// tag universe), so absence of a declaration is never read as "clean".
func (p *Program) InputState() AbsState {
	st := NewAbsState(p.Universe)
	declared := map[string]struct{}{}
	for _, in := range p.M.Inputs {
		declared[in.Var] = struct{}{}
		iv := TopInterval()
		if in.Lo != nil {
			iv = iv.RefineGE(*in.Lo)
		}
		if in.Hi != nil {
			iv = iv.RefineLE(*in.Hi)
		}
		tags := p.Universe.Clone()
		if in.Tags != nil {
			tags = TagSetOf(*in.Tags)
		}
		st.Set(in.Var, AbsVal{Interval: iv, Tags: tags})
	}
	for _, g := range p.Globals {
		if _, ok := declared[g]; !ok {
			st.Set(g, TopVal(p.Universe))
		}
	}
	return st
}

// AssumptionState builds the entry assumption for a block from a claim list.
func (p *Program) AssumptionState(blockID string, claims []Claim) (AbsState, map[string]string, error) {
	st := NewAbsState(p.Universe)
	resolved := map[string]string{}
	mentioned := map[string]struct{}{}
	for _, c := range claims {
		q, err := p.Sc.ResolveClaim(blockID, c.Var)
		if err != nil {
			return AbsState{}, nil, err
		}
		if prev, dup := resolved[c.Var]; dup && prev != q {
			return AbsState{}, nil, fmt.Errorf("claim %q resolves ambiguously", c.Var)
		}
		resolved[c.Var] = q
		if _, dup := mentioned[q]; dup {
			// Multiple claims for one variable are allowed; they conjoin.
		}
		mentioned[q] = struct{}{}
		st = st.AssumesClaim(q, c)
	}
	// All globals and this block's procedure locals are tracked. Unmentioned
	// ones are Top.
	for _, g := range p.Globals {
		if _, ok := mentioned[g]; !ok {
			st.Set(g, TopVal(p.Universe))
		}
	}
	procID := p.Sc.ProcOf(blockID)
	for l := range p.Sc.Procs[procID] {
		q := QualifiedVar(procID, l)
		if _, ok := mentioned[q]; !ok {
			st.Set(q, TopVal(p.Universe))
		}
	}
	return st, resolved, nil
}

// claimsKey is a canonical encoding of a claim list (after resolution).
func claimsKey(claims []Claim, resolved map[string]string) string {
	type pair struct {
		name string
		enc  string
	}
	ps := make([]pair, 0, len(claims))
	for _, c := range claims {
		name := c.Var
		if q, ok := resolved[c.Var]; ok {
			name = q
		}
		var b strings.Builder
		b.WriteString(name)
		if c.Lo != nil {
			fmt.Fprintf(&b, "|lo=%d", *c.Lo)
		}
		if c.Hi != nil {
			fmt.Fprintf(&b, "|hi=%d", *c.Hi)
		}
		if c.Tags != nil {
			b.WriteString("|tags=")
			sorted := append([]string(nil), (*c.Tags)...)
			sort.Strings(sorted)
			b.WriteString(strings.Join(sorted, ","))
		}
		ps = append(ps, pair{name, b.String()})
	}
	sort.Slice(ps, func(i, j int) bool { return ps[i].enc < ps[j].enc })
	var b strings.Builder
	for _, p := range ps {
		fmt.Fprintf(&b, "%d:%s;", len(p.enc), p.enc)
	}
	return b.String()
}

func hashBlock(code []Instruction) string {
	var b strings.Builder
	for _, ins := range code {
		fmt.Fprintf(&b, "%s|%s|%s|%s|%s|%s|%d|%s|%s;", ins.Op, ins.Dest, ins.Mark, ins.Label, ins.Target, ins.Else, ins.Int0(), exprKey(ins.Expr), condKey(ins.Cond))
	}
	sum := sha256.Sum256([]byte(b.String()))
	return hex.EncodeToString(sum[:8])
}

func (ins Instruction) Int0() int64 {
	if ins.Cond != nil {
		return ins.Cond.Int
	}
	if ins.Expr != nil && ins.Expr.Kind == "const" {
		return ins.Expr.Int
	}
	return 0
}

func exprKey(e *Expr) string {
	if e == nil {
		return ""
	}
	var b strings.Builder
	fmt.Fprintf(&b, "%s:%s:%d", e.Kind, e.Var, e.Int)
	if len(e.Args) > 0 {
		b.WriteByte('(')
		for i := range e.Args {
			if i > 0 {
				b.WriteByte(',')
			}
			b.WriteString(exprKey(&e.Args[i]))
		}
		b.WriteByte(')')
	}
	return b.String()
}

func condKey(c *Cond) string {
	if c == nil {
		return ""
	}
	return fmt.Sprintf("%s%s%d", c.Var, c.Op, c.Int)
}

func (p *Program) computeReachability(removed map[string]bool) map[string]bool {
	seen := map[string]bool{}
	var stack []string
	if !removed[p.M.Entry+":entry"] {
		stack = append(stack, p.M.Entry)
	}
	for len(stack) > 0 {
		n := stack[len(stack)-1]
		stack = stack[:len(stack)-1]
		if seen[n] {
			continue
		}
		seen[n] = true
		for _, e := range p.Succ[n] {
			if removed[e.Key()] {
				continue
			}
			if !seen[e.To] {
				stack = append(stack, e.To)
			}
		}
	}
	return seen
}

func checkIdent(s string, allowDash bool) error {
	if s == "" {
		return fmt.Errorf("empty identifier")
	}
	for i, r := range s {
		switch {
		case r >= 'a' && r <= 'z':
		case r >= 'A' && r <= 'Z':
		case r >= '0' && r <= '9':
			if i == 0 {
				return fmt.Errorf("identifier %q starts with a digit", s)
			}
		case r == '_':
		case r == '-' && allowDash:
		case r == '.':
			return fmt.Errorf("identifier %q contains '.', which is reserved for qualification", s)
		default:
			return fmt.Errorf("identifier %q contains invalid rune %q", s, r)
		}
	}
	return nil
}
