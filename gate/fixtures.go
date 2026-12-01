package gate

// Reusable example programs shared by the CLI's "examples" command and the
// tests. They are ordinary package code (not test-only) so both can build the
// same fixtures and stay in sync.

// stamper returns a function mapping a block id to its head instruction index,
// so fixtures never hardcode instruction numbers.
type stamper func(block string) int

func stampFor(p *Program) stamper {
	return func(block string) int {
		b, ok := p.ByID[block]
		if !ok {
			panic("no such block: " + block)
		}
		return b.Head
	}
}

// CountedLoop is a minimal single-procedure counted loop with a publish tail:
//
//	start: i := 0; goto loop
//	loop:  if i < bound goto body else exit
//	body:  i := i + 1; goto loop
//	exit:  publish 0
func CountedLoop(bound int64) *Manifest {
	pb := NewProg()
	pb.Proc("main", "i")
	pb.Entry("start")
	pb.Block("main", "start")
	pb.Assign("i", Const(0))
	pb.Branch(Lt("i", bound), "loop", "loop")
	pb.Block("main", "loop")
	pb.Branch(Lt("i", bound), "body", "exit")
	pb.Block("main", "body")
	pb.Assign("i", Add(Var("i"), Const(1)))
	pb.Branch(Lt(Var("i").Var, bound+1), "loop", "loop")
	pb.Block("main", "exit")
	pb.Publish("out", Const(0))
	return pb.Manifest()
}

// GoodLoopCert is a correct certificate for CountedLoop(bound): invariant and
// breakpoint on loop are i in [0,bound].
func GoodLoopCert(p *Program, bound int64) *Certificate {
	at := stampFor(p)
	return &Certificate{
		Invariants: []Invariant{
			{Block: "start", At: at("start"), Claims: []Claim{NoTagConstraint("i")}},
			{Block: "loop", At: at("loop"), Claims: []Claim{Range("i", 0, bound)}},
			{Block: "body", At: at("body"), Claims: []Claim{Range("i", 0, bound-1)}},
			{Block: "exit", At: at("exit"), Claims: []Claim{Range("i", bound, bound)}},
		},
		Breakpoints: []Breakpoint{
			{Header: "loop", At: at("loop"), Claims: []Claim{Range("i", 0, bound)}},
		},
	}
}

// TwoProcs builds two procedures, each with a local named "i", looping to
// different bounds. The exit of P2 publishes a clean constant.
func TwoProcs(bound1, bound2 int64) (*Manifest, *Program) {
	pb := NewProg()
	pb.Proc("P1", "i")
	pb.Proc("P2", "i")
	pb.Entry("a")
	pb.Block("P1", "a")
	pb.Assign("i", Const(0))
	pb.Branch(Lt("i", bound1), "h1", "h1")
	pb.Block("P1", "h1")
	pb.Branch(Lt("i", bound1), "b1", "e1")
	pb.Block("P1", "b1")
	pb.Assign("i", Add(Var("i"), Const(1)))
	pb.Branch(Lt(Var("i").Var, bound1+1), "h1", "h1")
	pb.Block("P1", "e1")
	pb.Branch(Eq("i", -1), "a2", "a2")

	pb.Block("P2", "a2")
	pb.Assign("i", Const(0))
	pb.Branch(Lt("i", bound2), "h2", "h2")
	pb.Block("P2", "h2")
	pb.Branch(Lt("i", bound2), "b2", "e2")
	pb.Block("P2", "b2")
	pb.Assign("i", Add(Var("i"), Const(1)))
	pb.Branch(Lt(Var("i").Var, bound2+1), "h2", "h2")
	pb.Block("P2", "e2")
	pb.Publish("out", Const(0))

	m := pb.Manifest()
	p, err := LoadProgram(m)
	if err != nil {
		panic(err)
	}
	return m, p
}

// TwoProcsCert is the correct certificate for TwoProcs.
func TwoProcsCert(p *Program, bound1, bound2 int64) *Certificate {
	at := stampFor(p)
	return &Certificate{
		Invariants: []Invariant{
			{Block: "a", At: at("a"), Claims: []Claim{NoTagConstraint("i")}},
			{Block: "h1", At: at("h1"), Claims: []Claim{Range("i", 0, bound1)}},
			{Block: "b1", At: at("b1"), Claims: []Claim{Range("i", 0, bound1-1)}},
			{Block: "e1", At: at("e1"), Claims: []Claim{Range("i", bound1, bound1)}},
			{Block: "a2", At: at("a2"), Claims: []Claim{NoTagConstraint("i")}},
			{Block: "h2", At: at("h2"), Claims: []Claim{Range("i", 0, bound2)}},
			{Block: "b2", At: at("b2"), Claims: []Claim{Range("i", 0, bound2-1)}},
			{Block: "e2", At: at("e2"), Claims: []Claim{Range("i", bound2, bound2)}},
		},
		Breakpoints: []Breakpoint{
			{Header: "h1", At: at("h1"), Claims: []Claim{Range("i", 0, bound1)}},
			{Header: "h2", At: at("h2"), Claims: []Claim{Range("i", 0, bound2)}},
		},
	}
}

// Prunable builds a guard whose true arm is dead for every input:
//
//	start: i := 0; t := 0; goto check
//	check: if i > 5 goto hot else cold     (hot is unreachable: i == 0)
//	hot:   t := tag(secret)(i); publish t
//	cold:  publish 0
//
// Pruning check -[true]-> hot is exactly legal when the invariant bounds i<=5.
func Prunable() (*Manifest, *Program) {
	pb := NewProg()
	pb.Proc("main", "i", "t")
	pb.Restricted("secret")
	pb.Entry("start")
	pb.Block("main", "start")
	pb.Assign("i", Const(0))
	pb.Assign("t", Const(0))
	pb.Branch(Eq("i", 0), "check", "check")
	pb.Block("main", "check")
	pb.Branch(Gt("i", 5), "hot", "cold")
	pb.Block("main", "hot")
	pb.Tag("t", "secret", Var("i"))
	pb.Publish("out", Var("t"))
	pb.Block("main", "cold")
	pb.Publish("out", Const(0))
	m := pb.Manifest()
	p, err := LoadProgram(m)
	if err != nil {
		panic(err)
	}
	return m, p
}

// PrunableCert is the certificate that prunes the dead hot edge. It derives
// instruction stamps from the program so it never goes stale.
func PrunableCert(p *Program) *Certificate {
	at := stampFor(p)
	return &Certificate{
		Invariants: []Invariant{
			{Block: "start", At: at("start"), Claims: []Claim{NoTagConstraint("i"), NoTagConstraint("t")}},
			{Block: "check", At: at("check"), Claims: []Claim{Range("i", 0, 0), Clean("t")}},
			{Block: "cold", At: at("cold"), Claims: []Claim{Range("i", 0, 0), Clean("t")}},
		},
		Pruned: []Prune{
			{From: "check", To: "hot", Guard: "true"},
		},
	}
}
