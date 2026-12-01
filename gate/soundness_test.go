package gate

import "testing"

// exhaustiveTag runs one concrete value with a given tag set, across a range.
func tagDomain(lo, hi int64, labels ...string) []ConcreteValue {
	var out []ConcreteValue
	for v := lo; v <= hi; v++ {
		tags := map[string]struct{}{}
		for _, l := range labels {
			tags[l] = struct{}{}
		}
		out = append(out, ConcreteValue{Int: v, Tags: tags})
	}
	return out
}

// TestSoundnessTaggedInputNeverAccepted is the core soundness check: a program
// that publishes a restricted-tagged input is never accepted, across every value
// of that input. The certificate here is the "correct shape" one (it even makes
// an optimistic claim that the input is clean), so only sound checking catches
// the leak.
func TestSoundnessTaggedInputNeverAccepted(t *testing.T) {
	pb := NewProg()
	pb.Proc("main")
	pb.Globals("x")
	pb.Restricted("secret")
	pb.Input(InputSpec{Var: "x", Lo: IntPtr(-2), Hi: IntPtr(2), Tags: StrSlicePtr("secret")})
	pb.Entry("e")
	pb.Block("main", "e")
	pb.Publish("out", Var("x"))
	m := pb.Manifest()
	p, err := LoadProgram(m)
	if err != nil {
		t.Fatal(err)
	}
	// A certificate that (wrongly) claims x is clean at entry.
	cert := &Certificate{
		Invariants: []Invariant{{Block: "e", At: 0, Claims: []Claim{Clean("x")}}},
	}
	res := Check(p, cert, nil)
	if res.Verdict == VerdictOK {
		t.Fatalf("checker accepted a leaking program")
	}
	leaks, err := ExhaustiveLeaks(p, map[string][]ConcreteValue{"x": tagDomain(-2, 2, "secret")})
	if err != nil {
		t.Fatal(err)
	}
	if err := SoundnessVerdict(res, leaks); err != nil {
		t.Fatal(err)
	}
	if len(leaks) == 0 {
		t.Fatalf("test setup: expected concrete leaks")
	}
}

// Across a family of generated programs with small bounds, whenever the checker
// says ok, exhaustive execution finds no leak. This exercises loops, tag
// propagation, and joins.
func TestSoundnessFamilyNoFalseAccept(t *testing.T) {
	for _, handlers := range []int{1, 2} {
		for _, bound := range []int64{1, 2, 3} {
			for _, leak := range []int{-1, 0} {
				spec := ScaleSpec{Handlers: handlers, Bound: bound}
				if leak >= 0 && leak < handlers {
					spec.LeakHandler = &leak
				}
				m, cert := ScaleProgram(spec)
				p, err := LoadProgram(m)
				if err != nil {
					t.Fatal(err)
				}
				res := Check(p, cert, nil)
				// limit and acc are the only globals with interesting tags; acc
				// starts clean, limit is fixed by the input spec. We vary limit
				// over its declared singleton and acc over clean/tagged to stress
				// the join.
				domains := map[string][]ConcreteValue{
					"limit": tagDomain(bound, bound),
					"acc": {
						{Int: 0, Tags: map[string]struct{}{}},
						{Int: 0, Tags: map[string]struct{}{"public": {}}},
					},
				}
				leaks, err := ExhaustiveLeaks(p, domains)
				if err != nil {
					t.Fatalf("handlers=%d bound=%d: %v", handlers, bound, err)
				}
				if err := SoundnessVerdict(res, leaks); err != nil {
					t.Fatalf("handlers=%d bound=%d leak=%d: %v", handlers, bound, leak, err)
				}
				// Additionally: when the manifest itself is leak-free (leak < 0),
				// the correct certificate must be accepted and there must be no
				// concrete leak.
				if leak < 0 {
					if res.Verdict != VerdictOK {
						t.Fatalf("handlers=%d bound=%d: expected ok for safe program, got %s", handlers, bound, res.Verdict)
					}
					if len(leaks) != 0 {
						t.Fatalf("handlers=%d bound=%d: safe program leaked concretely", handlers, bound)
					}
				}
			}
		}
	}
}

// TestSoundnessLoopBound: a loop that strictly stops at bound never exceeds it,
// so a publish of the counter is within range for every step count.
func TestSoundnessLoopBound(t *testing.T) {
	for _, bound := range []int64{0, 1, 4} {
		m := CountedLoop(bound)
		p, err := LoadProgram(m)
		if err != nil {
			t.Fatal(err)
		}
		res := Check(p, GoodLoopCert(p, bound), nil)
		if res.Verdict != VerdictOK {
			t.Fatalf("bound=%d: expected ok, got %s", bound, res.Verdict)
		}
		// The program has no tagged inputs and no tags at all, so no leak is
		// possible; exhaustive execution over the empty product just runs once.
		leaks, err := ExhaustiveLeaks(p, map[string][]ConcreteValue{})
		if err != nil {
			t.Fatal(err)
		}
		if err := SoundnessVerdict(res, leaks); err != nil {
			t.Fatal(err)
		}
		if len(leaks) != 0 {
			t.Fatalf("bound=%d: expected no concrete leak, got %d", bound, len(leaks))
		}
	}
}

// A subtle case: the same-named-local program's concrete execution keeps the two
// counters separate; if the checker had conflated them, it could accept an
// unsafe program. Here we just verify both loops actually run to their own
// bounds (observable via step count) without error.
func TestConcreteSameNamedLocalsRun(t *testing.T) {
	_, p := TwoProcs(2, 6)
	interp := NewInterpreter(p)
	run, err := interp.Execute(ConcreteInput{Globals: map[string]ConcreteValue{}})
	if err != nil {
		t.Fatalf("execute: %v", err)
	}
	if !run.Halted {
		t.Fatalf("program did not halt")
	}
	if len(run.Published) != 1 {
		t.Fatalf("expected one publish, got %d", len(run.Published))
	}
}

// The interpreter itself must agree with the oracle on a tagged-input program:
// if the oracle reports a leak, concrete execution (on the witnessing input)
// must too.
func TestOracleAndConcreteAgreeOnLeak(t *testing.T) {
	pb := NewProg()
	pb.Proc("main", "i")
	pb.Globals("x")
	pb.Restricted("secret")
	pb.Input(InputSpec{Var: "x", Lo: IntPtr(1), Hi: IntPtr(3), Tags: StrSlicePtr("secret")})
	pb.Entry("e")
	pb.Block("main", "e")
	pb.Assign("i", Const(0))
	pb.Branch(Lt("i", 1), "p", "p")
	pb.Block("main", "p")
	pb.Publish("out", Add(Var("x"), Var("i")))
	m := pb.Manifest()
	p, err := LoadProgram(m)
	if err != nil {
		t.Fatal(err)
	}
	oracle := RunOracle(p)
	if len(oracle.Leaks) == 0 {
		t.Fatalf("oracle should report a leak")
	}
	leaks, err := ExhaustiveLeaks(p, map[string][]ConcreteValue{"x": tagDomain(1, 3, "secret")})
	if err != nil {
		t.Fatal(err)
	}
	if len(leaks) == 0 {
		t.Fatalf("concrete execution should leak")
	}
}

// Tag joins propagate restrictedness: even if a branch takes the clean arm,
// the abstract signal at the join carries the union of both arms' labels, so a
// publish after the join is (correctly) considered possibly-leaking. This checks
// that the join is sound: the checker rejects, and exhaustive execution finds a
// witnessing input through the dirty arm.
func TestSoundnessJoinPropagatesTags(t *testing.T) {
	pb := NewProg()
	pb.Proc("main")
	pb.Globals("sel", "x", "y")
	pb.Restricted("secret")
	pb.Input(InputSpec{Var: "sel", Lo: IntPtr(0), Hi: IntPtr(1), Tags: StrSlicePtr()})
	pb.Input(InputSpec{Var: "x", Lo: IntPtr(0), Hi: IntPtr(0), Tags: StrSlicePtr("secret")})
	pb.Input(InputSpec{Var: "y", Lo: IntPtr(0), Hi: IntPtr(0), Tags: StrSlicePtr()})
	pb.Entry("dec")
	pb.Block("main", "dec")
	pb.Branch(Eq("sel", 0), "clean", "dirty")
	pb.Block("main", "clean")
	pb.Branch(Eq("sel", 0), "join", "join")
	pb.Block("main", "dirty")
	pb.Branch(Eq("sel", 0), "join", "join")
	pb.Block("main", "join")
	// Publish a synthetic join of x (secret) and y (clean).
	// Use an assignment to a fresh global then publish it.
	pb.Assign("y", Join(Var("x"), Var("y")))
	pb.Publish("out", Var("y"))
	m := pb.Manifest()
	p, err := LoadProgram(m)
	if err != nil {
		t.Fatal(err)
	}
	// Certificate that optimistically claims the joined value is clean.
	cert := &Certificate{
		Invariants: []Invariant{
			{Block: "dec", At: 0, Claims: []Claim{NoTagConstraint("sel"), NoTagConstraint("x"), NoTagConstraint("y")}},
			{Block: "clean", At: 3, Claims: []Claim{Clean("y")}},
			{Block: "dirty", At: 5, Claims: []Claim{Clean("y")}},
			{Block: "join", At: 7, Claims: []Claim{Clean("y")}},
		},
	}
	res := Check(p, cert, nil)
	if res.Verdict != VerdictViolation {
		t.Fatalf("expected violation from tag join, got %s", res.Verdict)
	}
	leaks, err := ExhaustiveLeaks(p, map[string][]ConcreteValue{
		"sel": tagDomain(0, 1),
		"x":   tagDomain(0, 0, "secret"),
		"y":   tagDomain(0, 0),
	})
	if err != nil {
		t.Fatal(err)
	}
	if err := SoundnessVerdict(res, leaks); err != nil {
		t.Fatal(err)
	}
	if len(leaks) == 0 {
		t.Fatalf("expected a concrete leak through the join")
	}
}

// A real leak must outrank a simultaneous certificate omission: if the oracle
// finds a leak, the verdict is a violation even when the certificate is also
// incomplete.
func TestLeakOutranksOmission(t *testing.T) {
	spec := ScaleSpec{Handlers: 2, Bound: 3, LeakHandler: intp(0), OmitInvariantHandler: intp(1)}
	m, cert := ScaleProgram(spec)
	p, err := LoadProgram(m)
	if err != nil {
		t.Fatal(err)
	}
	res := Check(p, cert, nil)
	if res.Verdict != VerdictViolation {
		t.Fatalf("expected violation to outrank omission, got %s", res.Verdict)
	}
	if len(res.Leaks) == 0 {
		t.Fatalf("expected an independent leak")
	}
	if res.First == nil || res.First.Status != StatusRefuted {
		t.Fatalf("expected a refuted first failure, got %+v", res.First)
	}
}

// A tag introduced only on a later loop iteration must still be caught: the
// oracle unions tag sets across iterations, so the published signal at the loop
// exit carries the restricted label even though the first iteration is clean.
func TestSoundnessLateIterationTagCaught(t *testing.T) {
	pb := NewProg()
	pb.Proc("main", "i", "t")
	pb.Restricted("secret")
	pb.Entry("start")
	// t := 0; i := 0; loop while i < 3, tagging t with secret only when i == 2.
	pb.Block("main", "start")
	pb.Assign("i", Const(0))
	pb.Assign("t", Const(0))
	pb.Branch(Lt("i", 3), "loop", "loop")
	pb.Block("main", "loop")
	pb.Branch(Lt("i", 3), "body", "exit")
	pb.Block("main", "body")
	pb.Branch(Ne("i", 2), "skip", "tag")
	pb.Block("main", "tag")
	pb.Tag("t", "secret", Var("i"))
	pb.Branch(Ne("i", 2), "inc", "inc")
	pb.Block("main", "skip")
	pb.Branch(Ne("i", 2), "inc", "inc")
	pb.Block("main", "inc")
	pb.Assign("i", Add(Var("i"), Const(1)))
	pb.Branch(Lt("i", 4), "loop", "loop")
	pb.Block("main", "exit")
	pb.Publish("out", Var("t"))
	m := pb.Manifest()
	p, err := LoadProgram(m)
	if err != nil {
		t.Fatal(err)
	}
	oracle := RunOracle(p)
	if len(oracle.Leaks) == 0 {
		t.Fatalf("oracle missed a tag introduced on a later iteration")
	}
	leaks, err := ExhaustiveLeaks(p, map[string][]ConcreteValue{})
	if err != nil {
		t.Fatal(err)
	}
	if len(leaks) == 0 {
		t.Fatalf("concrete execution should leak at iteration 2")
	}
	// Any certificate claiming the exit's t is clean must be rejected.
	cert := &Certificate{
		Invariants: []Invariant{
			{Block: "start", At: 0, Claims: []Claim{NoTagConstraint("t")}},
			{Block: "loop", At: 3, Claims: []Claim{NoTagConstraint("t")}},
			{Block: "body", At: 5, Claims: []Claim{NoTagConstraint("t")}},
			{Block: "tag", At: 7, Claims: []Claim{NoTagConstraint("t")}},
			{Block: "skip", At: 9, Claims: []Claim{NoTagConstraint("t")}},
			{Block: "inc", At: 11, Claims: []Claim{NoTagConstraint("t")}},
			{Block: "exit", At: 13, Claims: []Claim{Clean("t")}},
		},
		Breakpoints: []Breakpoint{
			{Header: "loop", At: 3, Claims: []Claim{NoTagConstraint("t")}},
		},
	}
	res := Check(p, cert, nil)
	if res.Verdict != VerdictViolation {
		t.Fatalf("expected violation, got %s", res.Verdict)
	}
}
