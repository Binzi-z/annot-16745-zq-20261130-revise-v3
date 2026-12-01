package gate

import "testing"

// A contradictory (bottom) invariant is not a license to prove anything: the
// INIT obligation for the block that assumes it must fail, because the universal
// input state cannot entail a contradiction. This guards against the classic
// "ex falso" shortcut where a false assumption discharges every downstream
// obligation.
func TestContradictoryInvariantCannotBootstrap(t *testing.T) {
	m := CountedLoop(3)
	p := mustLoad(t, m)
	cert := GoodLoopCert(p, 3)
	// Entry invariant: i >= 5 AND i <= 0 — contradictory, so i is bottom there.
	cert.Invariants[0].Claims = []Claim{AtLeast("i", 5), AtMost("i", 0)}
	res := Check(p, cert, nil)
	if res.Verdict != VerdictViolation {
		t.Fatalf("a contradictory entry invariant must be rejected, got %s", res.Verdict)
	}
	if res.First == nil || res.First.Kind != KindInit {
		t.Fatalf("expected the INIT obligation to fail first, got %+v", res.First)
	}
}

// Similarly, a contradictory loop breakpoint must be rejected at INIT/establish,
// not accepted because it makes the back edge vacuously safe.
func TestContradictoryBreakpointRejected(t *testing.T) {
	m := CountedLoop(3)
	p := mustLoad(t, m)
	cert := GoodLoopCert(p, 3)
	cert.Breakpoints[0].Claims = []Claim{AtLeast("i", 100), AtMost("i", 0)}
	cert.Invariants[1].Claims = []Claim{AtLeast("i", 100), AtMost("i", 0)}
	res := Check(p, cert, nil)
	if res.Verdict != VerdictViolation {
		t.Fatalf("a contradictory breakpoint must be rejected, got %s", res.Verdict)
	}
}

// A correct invariant that happens to restrict a variable tightly must still be
// accepted: the rejection above is about contradiction, not tightness.
func TestTightButConsistentInvariantAccepted(t *testing.T) {
	m := CountedLoop(0) // loop body never executes; i stays 0
	p := mustLoad(t, m)
	cert := GoodLoopCert(p, 0)
	res := Check(p, cert, nil)
	if res.Verdict != VerdictOK {
		t.Fatalf("expected ok for a tight consistent bound, got %s; first=%+v", res.Verdict, res.First)
	}
}
