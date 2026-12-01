package gate

import (
	"strings"
	"testing"
)

// ---------------------------------------------------------------------------
// Helpers
// ---------------------------------------------------------------------------

func mustLoad(t *testing.T, m *Manifest) *Program {
	t.Helper()
	p, err := LoadProgram(m)
	if err != nil {
		t.Fatalf("LoadProgram: %v", err)
	}
	return p
}

func obligationsOf(res *Result, kind ObligationKind) []Obligation {
	var out []Obligation
	for _, o := range res.Obligations {
		if o.Kind == kind {
			out = append(out, o)
		}
	}
	return out
}

// ---------------------------------------------------------------------------
// Basic acceptance and the four failure classes
// ---------------------------------------------------------------------------

func TestAcceptsCorrectLoop(t *testing.T) {
	m := CountedLoop(10)
	p := mustLoad(t, m)
	res := Check(p, GoodLoopCert(p, 10), nil)
	if res.Verdict != VerdictOK {
		t.Fatalf("expected ok, got %s; first=%+v", res.Verdict, res.First)
	}
	if len(obligationsOf(res, KindBreakpointUse)) != 1 {
		t.Fatalf("expected exactly one breakpoint-use obligation")
	}
	// The back edge must actually be proved (not vacuous).
	var backProved bool
	for _, o := range res.Obligations {
		if o.Kind == KindEdge && strings.Contains(o.Edge, "body->loop") && o.Status == StatusOK {
			backProved = true
		}
	}
	if !backProved {
		t.Fatalf("expected the body->loop back edge to be proved")
	}
}

func TestRejectsWrongLoopSummary(t *testing.T) {
	m := CountedLoop(10)
	p := mustLoad(t, m)
	cert := GoodLoopCert(p, 10)
	// The producer claims a tighter summary than the loop actually maintains.
	cert.Breakpoints[0].Claims = []Claim{Range("i", 0, 5)}
	cert.Invariants[1].Claims = []Claim{Range("i", 0, 5)}
	res := Check(p, cert, nil)
	if res.Verdict != VerdictViolation {
		t.Fatalf("expected safety-violation, got %s; first=%+v", res.Verdict, res.First)
	}
	if res.First == nil || res.First.Status != StatusRefuted {
		t.Fatalf("expected a refuted first obligation, got %+v", res.First)
	}
	if !strings.Contains(res.First.Statement, "breakpoint") && res.First.Kind != KindEdge {
		t.Logf("first obligation: %s :: %s", res.First.Statement, res.First.Detail)
	}
}

func TestMissingBreakpointIsOmission(t *testing.T) {
	m := CountedLoop(10)
	p := mustLoad(t, m)
	cert := GoodLoopCert(p, 10)
	cert.Breakpoints = nil
	res := Check(p, cert, nil)
	if res.Verdict != VerdictOmission {
		t.Fatalf("expected certificate-omission, got %s; first=%+v", res.Verdict, res.First)
	}
	if res.First.Kind != KindBreakpointAbsent {
		t.Fatalf("expected missing-breakpoint first, got %s", res.First.Kind)
	}
}

func TestMissingInvariantIsOmission(t *testing.T) {
	m := CountedLoop(10)
	p := mustLoad(t, m)
	cert := GoodLoopCert(p, 10)
	// Drop the exit block invariant; the publish then cannot be certified.
	var kept []Invariant
	for _, iv := range cert.Invariants {
		if iv.Block != "exit" {
			kept = append(kept, iv)
		}
	}
	cert.Invariants = kept
	res := Check(p, cert, nil)
	if res.Verdict != VerdictOmission {
		t.Fatalf("expected certificate-omission, got %s; first=%+v", res.Verdict, res.First)
	}
	if res.First.Kind != KindInvariantAbsent {
		t.Fatalf("expected missing-invariant first, got %s", res.First.Kind)
	}
}

// stale invariant: correct claims but stamped at the wrong instruction. This is
// a refutation, not an omission, because the producer made a claim that cannot
// refer to anything.
func TestStaleAnnotationIsRefuted(t *testing.T) {
	m := CountedLoop(10)
	p := mustLoad(t, m)
	cert := GoodLoopCert(p, 10)
	cert.Invariants[2].At = 999
	res := Check(p, cert, nil)
	if res.Verdict != VerdictViolation {
		t.Fatalf("expected safety-violation, got %s; first=%+v", res.Verdict, res.First)
	}
}

// A genuine leak: the loop body tags the published signal with a restricted
// label. The certificate is otherwise the "good" one, so only the independent
// traversal (not the certificate) catches it.
func TestRestrictedTagAtPublicPoint(t *testing.T) {
	pb := NewProg()
	pb.Proc("main", "i")
	pb.Restricted("secret")
	pb.Globals("x")
	pb.Input(InputSpec{Var: "x", Tags: StrSlicePtr("secret")})
	pb.Entry("start")
	pb.Block("main", "start")
	pb.Assign("i", Const(0))
	pb.Branch(Lt("i", 3), "p", "p")
	pb.Block("main", "p")
	pb.Publish("out", Var("x"))
	m := pb.Manifest()
	p := mustLoad(t, m)
	cert := &Certificate{
		Invariants: []Invariant{
			{Block: "start", At: 0, Claims: []Claim{NoTagConstraint("i"), NoTagConstraint("x")}},
			{Block: "p", At: 3, Claims: []Claim{NoTagConstraint("i"), NoTagConstraint("x")}},
		},
	}
	res := Check(p, cert, nil)
	if res.Verdict != VerdictViolation {
		t.Fatalf("expected safety-violation, got %s", res.Verdict)
	}
	if len(res.Leaks) != 1 || res.Leaks[0].Restricted[0] != "secret" {
		t.Fatalf("expected one independent leak naming secret, got %+v", res.Leaks)
	}
}

// ---------------------------------------------------------------------------
// Same-named variables at different positions
// ---------------------------------------------------------------------------

func TestSameNamedLocalsAcrossProceduresAccepted(t *testing.T) {
	_, p := TwoProcs(3, 7)
	res := Check(p, TwoProcsCert(p, 3, 7), nil)
	if res.Verdict != VerdictOK {
		for _, o := range res.Obligations {
			if o.Status != StatusOK {
				t.Logf("non-ok %s [%s] %s :: %s", o.ID, o.Status, o.Statement, o.Detail)
			}
		}
		t.Fatalf("expected ok, got %s", res.Verdict)
	}
	// Directly confirm resolution differs by procedure.
	q1, err1 := p.Sc.Resolve("h1", "i")
	q2, err2 := p.Sc.Resolve("h2", "i")
	if err1 != nil || err2 != nil {
		t.Fatalf("resolve: %v %v", err1, err2)
	}
	if q1 == q2 {
		t.Fatalf("same-named locals collapsed to one identity: %q", q1)
	}
	if q1 != "P1.i" || q2 != "P2.i" {
		t.Fatalf("unexpected qualified names: %q %q", q1, q2)
	}
}

// A certificate that gives the two same-named locals the *same* bound would be
// wrong for one of them; conflation is exactly what must not happen. Here we
// give P2's loop P1's tighter bound and expect refutation.
func TestCrossedSameNamedLocalsRefuted(t *testing.T) {
	_, p := TwoProcs(3, 7)
	cert := TwoProcsCert(p, 3, 7)
	// Overwrite h2/b2/e2 with P1's bound (3) instead of P2's (7).
	for i := range cert.Invariants {
		switch cert.Invariants[i].Block {
		case "h2":
			cert.Invariants[i].Claims = []Claim{Range("i", 0, 3)}
		case "b2":
			cert.Invariants[i].Claims = []Claim{Range("i", 0, 2)}
		case "e2":
			cert.Invariants[i].Claims = []Claim{Range("i", 3, 3)}
		}
	}
	for i := range cert.Breakpoints {
		if cert.Breakpoints[i].Header == "h2" {
			cert.Breakpoints[i].Claims = []Claim{Range("i", 0, 3)}
		}
	}
	res := Check(p, cert, nil)
	if res.Verdict != VerdictViolation {
		t.Fatalf("expected safety-violation from crossed locals, got %s; first=%+v", res.Verdict, res.First)
	}
}

// A claim that tries to name another procedure's local from the wrong position
// must not resolve; it is a refutation, not a silent acceptance.
func TestCrossProcedureClaimDoesNotResolve(t *testing.T) {
	_, p := TwoProcs(3, 7)
	cert := TwoProcsCert(p, 3, 7)
	// In h1 (procedure P1), claim about P2.i — illegal cross-position reference.
	for i := range cert.Invariants {
		if cert.Invariants[i].Block == "h1" {
			cert.Invariants[i].Claims = append(cert.Invariants[i].Claims, AtMost("P2.i", 7))
		}
	}
	res := Check(p, cert, nil)
	if res.Verdict != VerdictViolation {
		t.Fatalf("expected safety-violation for cross-procedure claim, got %s", res.Verdict)
	}
}

// ---------------------------------------------------------------------------
// Path pruning: exactly legal vs. hiding a live path
// ---------------------------------------------------------------------------

func TestPathPruningExactlyLegal(t *testing.T) {
	_, p := Prunable()
	res := Check(p, PrunableCert(p), nil)
	if res.Verdict != VerdictOK {
		for _, o := range res.Obligations {
			if o.Status != StatusOK {
				t.Logf("non-ok %s [%s] %s :: %s", o.ID, o.Status, o.Statement, o.Detail)
			}
		}
		t.Fatalf("expected ok for exactly-legal prune, got %s", res.Verdict)
	}
	pr := obligationsOf(res, KindPrune)
	if len(pr) != 1 || pr[0].Status != StatusOK {
		t.Fatalf("expected the prune legality obligation to pass, got %+v", pr)
	}
	if len(res.Leaks) != 0 {
		t.Fatalf("expected no leak: the hot path is genuinely dead, got %+v", res.Leaks)
	}
}

// Pruning the *cold* edge hides a live path; the prune must be rejected.
func TestPathPruningHidesLivePath(t *testing.T) {
	_, p := Prunable()
	cert := PrunableCert(p)
	cert.Pruned = []Prune{{From: "check", To: "cold", Guard: "false"}}
	res := Check(p, cert, nil)
	if res.Verdict != VerdictViolation {
		t.Fatalf("expected safety-violation for illegal prune, got %s; first=%+v", res.Verdict, res.First)
	}
	pr := obligationsOf(res, KindPrune)
	if len(pr) != 1 || pr[0].Status != StatusRefuted {
		t.Fatalf("expected the prune obligation to be refuted, got %+v", pr)
	}
}

// A prune of an edge that does not exist is structurally impossible and must be
// refuted, not ignored.
func TestPruneOfNonexistentEdgeRefuted(t *testing.T) {
	_, p := Prunable()
	cert := PrunableCert(p)
	cert.Pruned = []Prune{{From: "check", To: "nowhere", Guard: "true"}}
	res := Check(p, cert, nil)
	if res.Verdict != VerdictViolation {
		t.Fatalf("expected safety-violation, got %s", res.Verdict)
	}
}

// An exactly-legal prune must *not* be confused with an over-prune. Here the
// invariant is too loose to justify the prune, even though a tighter one might;
// "exactly legal" is the standard, so this is rejected.
func TestPruneRequiresExactlyLegal(t *testing.T) {
	_, p := Prunable()
	cert := PrunableCert(p)
	// Loosen check's bound so i>5 is not clearly infeasible under the claim.
	cert.Invariants[1].Claims = []Claim{Range("i", 0, 10), Clean("t")}
	cert.Invariants[2].Claims = []Claim{Range("i", 0, 10), Clean("t")}
	res := Check(p, cert, nil)
	if res.Verdict != VerdictViolation {
		t.Fatalf("expected safety-violation when prune is not justified, got %s", res.Verdict)
	}
	pr := obligationsOf(res, KindPrune)
	if len(pr) != 1 || pr[0].Status != StatusRefuted {
		t.Fatalf("expected prune refuted, got %+v", pr)
	}
}

// ---------------------------------------------------------------------------
// Determinism and obligation ordering
// ---------------------------------------------------------------------------

func TestFirstFailureIsDeterministic(t *testing.T) {
	m := CountedLoop(10)
	p := mustLoad(t, m)
	cert := GoodLoopCert(p, 10)
	cert.Breakpoints[0].Claims = []Claim{Range("i", 0, 5)}
	cert.Invariants[1].Claims = []Claim{Range("i", 0, 5)}
	var first string
	for i := 0; i < 20; i++ {
		res := Check(p, cert, nil)
		if res.First == nil {
			t.Fatal("expected a first failure")
		}
		if i == 0 {
			first = res.First.ID
			continue
		}
		if res.First.ID != first {
			t.Fatalf("first failure changed between runs: %q vs %q", first, res.First.ID)
		}
	}
}
