package gate

// A tiny construction DSL used by the bundled examples, the scale generator and
// the tests. It only builds Manifest / Certificate values; it performs no
// checking, so it can be used to construct deliberately broken inputs.

// ProgBuilder accumulates blocks and instructions, assigning instruction
// numbers densely as instructions are emitted.
type ProgBuilder struct {
	vars       []string
	restricted []string
	inputs     []InputSpec
	procs      []Procedure
	blocks     []Block
	code       []Instruction
	entry      string
}

func NewProg() *ProgBuilder { return &ProgBuilder{} }

func (b *ProgBuilder) Globals(vs ...string) *ProgBuilder { b.vars = append(b.vars, vs...); return b }
func (b *ProgBuilder) Restricted(ls ...string) *ProgBuilder {
	b.restricted = append(b.restricted, ls...)
	return b
}
func (b *ProgBuilder) Input(in InputSpec) *ProgBuilder { b.inputs = append(b.inputs, in); return b }
func (b *ProgBuilder) Entry(id string) *ProgBuilder    { b.entry = id; return b }

// Proc declares a subprocedure with its scoped local variables.
func (b *ProgBuilder) Proc(id string, locals ...string) *ProgBuilder {
	b.procs = append(b.procs, Procedure{ID: id, Locals: append([]string(nil), locals...)})
	return b
}

// Block starts a block belonging to procedure proc.
func (b *ProgBuilder) Block(proc, id string) *ProgBuilder {
	b.blocks = append(b.blocks, Block{ID: id, Proc: proc, Head: len(b.code)})
	return b
}

func (b *ProgBuilder) Assign(dest string, e Expr) *ProgBuilder {
	b.code = append(b.code, Instruction{Op: OpAssign, Dest: dest, Expr: &e})
	return b
}

func (b *ProgBuilder) Tag(dest, mark string, e Expr) *ProgBuilder {
	b.code = append(b.code, Instruction{Op: OpTag, Dest: dest, Mark: mark, Expr: &e})
	return b
}

func (b *ProgBuilder) Branch(c Cond, target, elseTo string) *ProgBuilder {
	b.code = append(b.code, Instruction{Op: OpBranch, Cond: &c, Target: target, Else: elseTo})
	return b
}

func (b *ProgBuilder) Publish(label string, e Expr) *ProgBuilder {
	b.code = append(b.code, Instruction{Op: OpPublish, Label: label, Expr: &e})
	return b
}

// Manifest finalises the last block's End and returns the manifest. Blocks must
// have been started with Block and finalised implicitly here.
func (b *ProgBuilder) Manifest() *Manifest {
	// Close the last block lazily: every block's End is the head of the next
	// block, or the end of code for the last.
	blocks := make([]Block, len(b.blocks))
	copy(blocks, b.blocks)
	for i := range blocks {
		if i+1 < len(blocks) {
			blocks[i].End = blocks[i+1].Head
		} else {
			blocks[i].End = len(b.code)
		}
	}
	return &Manifest{
		Vars:       append([]string(nil), b.vars...),
		Restricted: append([]string(nil), b.restricted...),
		Inputs:     append([]InputSpec(nil), b.inputs...),
		Procs:      append([]Procedure(nil), b.procs...),
		Blocks:     blocks,
		Code:       append([]Instruction(nil), b.code...),
		Entry:      b.entry,
	}
}

// ---- expression shorthands ----

func Const(v int64) Expr   { return Expr{Kind: "const", Int: v} }
func Var(name string) Expr { return Expr{Kind: "var", Var: name} }
func Add(a, b Expr) Expr   { return Expr{Kind: "add", Args: []Expr{a, b}} }
func Sub(a, b Expr) Expr   { return Expr{Kind: "sub", Args: []Expr{a, b}} }
func Mul(a, b Expr) Expr   { return Expr{Kind: "mul", Args: []Expr{a, b}} }
func Join(a, b Expr) Expr  { return Expr{Kind: "join", Args: []Expr{a, b}} }
func Max(a, b Expr) Expr   { return Expr{Kind: "max", Args: []Expr{a, b}} }
func Min(a, b Expr) Expr   { return Expr{Kind: "min", Args: []Expr{a, b}} }

func Lt(name string, k int64) Cond { return Cond{Var: name, Op: "<", Int: k} }
func Le(name string, k int64) Cond { return Cond{Var: name, Op: "<=", Int: k} }
func Gt(name string, k int64) Cond { return Cond{Var: name, Op: ">", Int: k} }
func Ge(name string, k int64) Cond { return Cond{Var: name, Op: ">=", Int: k} }
func Eq(name string, k int64) Cond { return Cond{Var: name, Op: "==", Int: k} }
func Ne(name string, k int64) Cond { return Cond{Var: name, Op: "!=", Int: k} }

// ---- claim shorthands ----

func IntPtr(v int64) *int64 { return &v }

// StrSlicePtr returns a non-nil pointer to a copy of v. Crucially, the pointed
// slice is always non-nil (an empty, allocated slice for no arguments), so it
// marshals to `[]` rather than `null`. A nil pointer means "no constraint"; an
// empty-but-present slice means "clean". Conflating the two would silently turn
// a cleanliness requirement into an unconstrained claim across JSON.
func StrSlicePtr(v ...string) *[]string {
	s := make([]string, len(v))
	copy(s, v)
	return &s
}

// Range builds a bounded claim.
func Range(name string, lo, hi int64) Claim {
	return Claim{Var: name, Lo: IntPtr(lo), Hi: IntPtr(hi)}
}

// AtMost / AtLeast build one-sided claims.
func AtMost(name string, hi int64) Claim  { return Claim{Var: name, Hi: IntPtr(hi)} }
func AtLeast(name string, lo int64) Claim { return Claim{Var: name, Lo: IntPtr(lo)} }

// Clean asserts a variable carries no provenance labels at all.
func Clean(name string) Claim { return Claim{Var: name, Tags: StrSlicePtr()} }

// Tagged asserts a variable's labels are a subset of the given set.
func Tagged(name string, labels ...string) Claim {
	return Claim{Var: name, Tags: StrSlicePtr(labels...)}
}

// NoTagConstraint says nothing about tags; useful when only a range matters.
func NoTagConstraint(name string) Claim { return Claim{Var: name} }
