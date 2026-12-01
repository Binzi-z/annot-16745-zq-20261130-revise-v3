package gate

import (
	"testing"
)

// TestReproofScaling reports how the re-proof count scales with the number of
// shared subprocedures. Correcting one handler's certificate should re-prove
// O(1) nodes, while the total grows with the handler count; the reuse fraction
// therefore rises as the program scales. This is the measurement the task asks
// for ("对证书更正后实际重新证明的节点数做测量").
func TestReproofScaling(t *testing.T) {
	type row struct {
		handlers, total, reused, reproved int
	}
	var rows []row
	for _, handlers := range []int{2, 4, 8, 16} {
		spec := ScaleSpec{Handlers: handlers, Bound: 4, OmitInvariantHandler: intp(handlers / 2)}
		m, certA := ScaleProgram(spec)
		p, err := LoadProgram(m)
		if err != nil {
			t.Fatal(err)
		}
		fixedSpec := spec
		fixedSpec.OmitInvariantHandler = nil
		_, certB := ScaleProgram(fixedSpec)
		resB, stats := ReproofAfterCorrection(p, certA, certB)
		if resB.Verdict != VerdictOK {
			t.Fatalf("handlers=%d: corrected cert should be ok, got %s", handlers, resB.Verdict)
		}
		rows = append(rows, row{handlers, stats.Cacheable, stats.Reused, stats.Reproved})
	}
	for _, r := range rows {
		t.Logf("handlers=%2d: cacheable=%3d reused=%3d reproved=%3d (reprove fraction %.0f%%)",
			r.handlers, r.total, r.reused, r.reproved, 100*float64(r.reproved)/float64(r.total))
	}
	// The re-proof count for a single-handler correction should not grow with the
	// program size: the correction is local, so reproved nodes stay bounded.
	for _, r := range rows {
		if r.reproved > 20 {
			t.Fatalf("handlers=%d: re-proved %d nodes, expected a small local set", r.handlers, r.reproved)
		}
	}
	// And reuse should be a strict majority for the larger programs.
	last := rows[len(rows)-1]
	if last.reused*2 <= last.total {
		t.Fatalf("expected reuse majority at scale: %+v", last)
	}
}

// TestReproofNoCorrectionReusesEverything: replaying the *same* certificate
// against a warm cache re-proves nothing.
func TestReproofNoCorrectionReusesEverything(t *testing.T) {
	m, cert := ScaleProgram(ScaleSpec{Handlers: 4, Bound: 3})
	p, err := LoadProgram(m)
	if err != nil {
		t.Fatal(err)
	}
	_, stats := ReproofAfterCorrection(p, cert, cert)
	if stats.Reproved != 0 {
		t.Fatalf("replaying an identical certificate should re-prove nothing, got %+v", stats)
	}
	if stats.Reused != stats.Cacheable {
		t.Fatalf("expected all cacheable nodes reused, got %+v", stats)
	}
}

// TestReproofWrongThenFixed: a certificate with a *false* claim seeds no cache
// entry for the refuted node, so the corrected certificate must re-prove it.
func TestReproofWrongThenFixed(t *testing.T) {
	spec := ScaleSpec{Handlers: 3, Bound: 4}
	m, good := ScaleProgram(spec)
	p, err := LoadProgram(m)
	if err != nil {
		t.Fatal(err)
	}
	// A bad certificate: break handler 1's invariant with an impossible bound.
	bad := *good
	bad.Invariants = append([]Invariant(nil), good.Invariants...)
	for i := range bad.Invariants {
		if bad.Invariants[i].Block == "handler1" {
			bad.Invariants[i].Claims = []Claim{Range("i", 99, 100)}
		}
	}
	if res := Check(p, &bad, nil); res.Verdict == VerdictOK {
		t.Fatalf("bad certificate should not be accepted")
	}
	resB, stats := ReproofAfterCorrection(p, &bad, good)
	if resB.Verdict != VerdictOK {
		t.Fatalf("corrected certificate should be ok, got %s", resB.Verdict)
	}
	if stats.Reproved == 0 {
		t.Fatalf("expected the corrected (formerly refuted) nodes to be re-proved")
	}
}
