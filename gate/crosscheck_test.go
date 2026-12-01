package gate

import (
	"bytes"
	"encoding/json"
	"os"
	"strings"
	"testing"
)

// ---------------------------------------------------------------------------
// Cross-check: the certificate checker vs. the independent traversal
// ---------------------------------------------------------------------------

// The independent traversal must agree with a *sound* certificate: when the
// certificate proves safety, the oracle must see no leak, and vice versa.
func TestCrossCheckAgreesOnSafeProgram(t *testing.T) {
	for _, bound := range []int64{0, 1, 5, 50} {
		m := CountedLoop(bound)
		p := mustLoad(t, m)
		res := Check(p, GoodLoopCert(p, bound), nil)
		if res.Verdict != VerdictOK {
			t.Fatalf("bound %d: cert should prove safety, got %s", bound, res.Verdict)
		}
		oracle := RunOracle(p)
		if len(oracle.Leaks) != 0 {
			t.Fatalf("bound %d: oracle found a leak in a safe program: %+v", bound, oracle.Leaks)
		}
	}
}

// A wrong loop summary must be caught. Independently, the oracle must still see
// the true (tag-free) signal, confirming the mismatch is the summary's fault and
// not a genuine leak.
func TestCrossCheckWrongSummaryIsCertificateFault(t *testing.T) {
	m := CountedLoop(10)
	p := mustLoad(t, m)
	cert := GoodLoopCert(p, 10)
	cert.Breakpoints[0].Claims = []Claim{Range("i", 0, 5)}
	cert.Invariants[1].Claims = []Claim{Range("i", 0, 5)}
	res := Check(p, cert, nil)
	if res.Verdict != VerdictViolation {
		t.Fatalf("expected violation, got %s", res.Verdict)
	}
	if len(res.Leaks) != 0 {
		t.Fatalf("the oracle should see no real leak here; the fault is the summary: %+v", res.Leaks)
	}
}

// Same-named locals: the oracle must keep them apart. We build two procedures
// with "i" looping to different bounds and confirm the oracle's entry states
// track them separately. The oracle widens at loop headers for soundness, so we
// do not assert tight upper bounds; we assert the two identities never merge.
func TestCrossCheckSameNamedLocalsDistinct(t *testing.T) {
	_, p := TwoProcs(2, 9)
	oracle := RunOracle(p)
	s1, ok1 := oracle.Entry["h1"]
	s2, ok2 := oracle.Entry["h2"]
	if !ok1 || !ok2 {
		t.Fatalf("headers not reached by oracle")
	}
	if s1.Key() == s2.Key() {
		t.Fatalf("oracle merged same-named locals at different positions")
	}
	// Each header's state names its own procedure's local. P1.i may still be
	// carried as a live variable into P2 (the abstract state is whole-program),
	// but it must never be conflated with P2.i: the two are distinct keys.
	if _, ok := s1.Vals["P1.i"]; !ok {
		t.Fatalf("oracle's h1 state has no P1.i: %s", s1.Key())
	}
	if _, ok := s2.Vals["P2.i"]; !ok {
		t.Fatalf("oracle's h2 state has no P2.i: %s", s2.Key())
	}
	// If both are present in a single state, they must be independent entries
	// (different qualified keys), never one variable masquerading as two.
	if a, ok := s2.Vals["P1.i"]; ok {
		b := s2.Vals["P2.i"]
		if a.String() == b.String() && s2.Key() == s1.Key() {
			t.Fatalf("same-named locals were merged")
		}
	}
}

// Path pruning: the oracle's edge feasibility must agree with "exactly legal".
func TestCrossCheckPruneFeasibility(t *testing.T) {
	_, p := Prunable()
	oracle := RunOracle(p)
	if oracle.EdgeFeasible["check->hot:true"] {
		t.Fatalf("oracle thinks the hot edge (i>5 with i==0) is feasible")
	}
	if !oracle.EdgeFeasible["check->cold:false"] {
		t.Fatalf("oracle should find the cold edge feasible")
	}
}

// A certificate that omits a needed invariant is an omission even when the
// independent traversal sees the program is safe.
func TestOmissionVersusViolationDistinguished(t *testing.T) {
	m := CountedLoop(6)
	p := mustLoad(t, m)

	// Omission: drop the exit invariant.
	omit := GoodLoopCert(p, 6)
	var kept []Invariant
	for _, iv := range omit.Invariants {
		if iv.Block != "exit" {
			kept = append(kept, iv)
		}
	}
	omit.Invariants = kept
	resOmit := Check(p, omit, nil)
	if resOmit.Verdict != VerdictOmission {
		t.Fatalf("expected omission, got %s", resOmit.Verdict)
	}
	if len(resOmit.Leaks) != 0 {
		t.Fatalf("omission case should have no real leak")
	}

	// Violation: a false claim in the summary.
	bad := GoodLoopCert(p, 6)
	bad.Breakpoints[0].Claims = []Claim{Range("i", 0, 1)}
	bad.Invariants[1].Claims = []Claim{Range("i", 0, 1)}
	resBad := Check(p, bad, nil)
	if resBad.Verdict != VerdictViolation {
		t.Fatalf("expected violation, got %s", resBad.Verdict)
	}
}

// ---------------------------------------------------------------------------
// Strict decoding
// ---------------------------------------------------------------------------

func TestStrictDecodeRejectsTrailing(t *testing.T) {
	mdata := mustJSON(t, goodManifestJSON())
	var m Manifest
	if err := decodeStrict(append(mdata, []byte(" {}\n")...), &m); err == nil {
		t.Fatal("expected trailing-data error")
	}
}

func TestStrictDecodeRejectsDuplicateKeys(t *testing.T) {
	bad := []byte(`{"vars":[],"vars":[],"procs":[],"blocks":[],"code":[],"entry":"x"}`)
	var m Manifest
	if err := decodeStrict(bad, &m); err == nil || !strings.Contains(err.Error(), "duplicate") {
		t.Fatalf("expected duplicate-key error, got %v", err)
	}
}

func TestStrictDecodeRejectsUnknownFields(t *testing.T) {
	bad := []byte(`{"vars":[],"procs":[],"blocks":[],"code":[],"entry":"x","surprise":1}`)
	var m Manifest
	if err := decodeStrict(bad, &m); err == nil {
		t.Fatal("expected unknown-field error")
	}
}

// A malformed certificate is an omission, because it makes no usable claims.
func TestMalformedCertificateIsOmission(t *testing.T) {
	pb := NewProg()
	pb.Proc("main")
	pb.Entry("only")
	pb.Block("main", "only")
	pb.Publish("out", Const(0))
	m := pb.Manifest()
	mdata := mustJSON(t, m)
	certData := []byte(`{"invariants": [ {"block": "only", "at": 0, "claims": []} ], "oops": true}`)
	res, err := CheckFiles(mdata, certData)
	if err != nil {
		t.Fatalf("CheckFiles: %v", err)
	}
	if res.Verdict != VerdictOmission {
		t.Fatalf("expected omission for malformed cert, got %s", res.Verdict)
	}
}

// ---------------------------------------------------------------------------
// Reproof measurement
// ---------------------------------------------------------------------------

// Correcting a single handler's certificate must reuse the proofs of untouched
// handlers and re-prove only the affected neighbourhood.
func TestReproofReusesAfterCorrection(t *testing.T) {
	spec := ScaleSpec{Handlers: 4, Bound: 5, OmitInvariantHandler: intp(2)}
	m, certA := ScaleProgram(spec)
	p := mustLoad(t, m)

	if res := Check(p, certA, nil); res.Verdict != VerdictOmission {
		t.Fatalf("certA should be an omission, got %s", res.Verdict)
	}

	fixedSpec := spec
	fixedSpec.OmitInvariantHandler = nil
	_, certB := ScaleProgram(fixedSpec)

	resB, stats := ReproofAfterCorrection(p, certA, certB)
	if resB.Verdict != VerdictOK {
		t.Fatalf("corrected certificate should prove safety, got %s; first=%+v", resB.Verdict, resB.First)
	}
	if stats.Reused == 0 {
		t.Fatalf("expected some obligations to be reused, got %+v", stats)
	}
	if stats.Reproved == 0 {
		t.Fatalf("expected the corrected handler to be re-proved, got %+v", stats)
	}
	if stats.Reused+stats.Reproved == 0 {
		t.Fatalf("no measured obligations: %+v", stats)
	}
	// The unaffected handlers' proofs should dominate: re-proofed nodes must be
	// a minority of the total for this small correction.
	if stats.Reproved*2 > stats.Cacheable {
		t.Fatalf("expected a minority of nodes re-proved, got %d/%d", stats.Reproved, stats.Cacheable)
	}
}

// A fresh cache (nil) re-proves everything, which is the baseline the reuse is
// measured against.
func TestReproofBaselineWithNilCache(t *testing.T) {
	m, cert := ScaleProgram(ScaleSpec{Handlers: 3, Bound: 4})
	p := mustLoad(t, m)
	res := Check(p, cert, nil)
	if res.Reproof.Reused != 0 {
		t.Fatalf("nil cache must not report reuse, got %+v", res.Reproof)
	}
	if res.Reproof.Reproved != res.Reproof.Cacheable {
		t.Fatalf("nil cache should re-prove all cacheable nodes: %+v", res.Reproof)
	}
}

// ---------------------------------------------------------------------------
// CLI
// ---------------------------------------------------------------------------

func TestCLICheckRoundTrip(t *testing.T) {
	m, cert := ScaleProgram(ScaleSpec{Handlers: 2, Bound: 3})
	mdata := mustJSON(t, m)
	cdata := mustJSON(t, cert)

	var out, errBuf bytes.Buffer
	code := Run([]string{"check", "-manifest", writeTemp(t, "m.json", mdata), "-cert", writeTemp(t, "c.json", cdata)}, &out, &errBuf)
	if code != 0 {
		t.Fatalf("expected exit 0, got %d; stderr=%s stdout=%s", code, errBuf.String(), out.String())
	}
	if !strings.Contains(out.String(), "verdict: ok") {
		t.Fatalf("unexpected output: %s", out.String())
	}
}

func TestCLICheckJSON(t *testing.T) {
	m, cert := ScaleProgram(ScaleSpec{Handlers: 2, Bound: 3, LeakHandler: intp(0)})
	var out, errBuf bytes.Buffer
	code := Run([]string{"check", "-manifest", writeTemp(t, "m.json", mustJSON(t, m)), "-cert", writeTemp(t, "c.json", mustJSON(t, cert)), "-json"}, &out, &errBuf)
	if code != 1 {
		t.Fatalf("expected exit 1 for violation, got %d", code)
	}
	var res Result
	if err := json.Unmarshal(out.Bytes(), &res); err != nil {
		t.Fatalf("output is not valid Result JSON: %v\n%s", err, out.String())
	}
	if res.Verdict != VerdictViolation {
		t.Fatalf("expected violation in JSON, got %s", res.Verdict)
	}
}

func TestCLIScaleCorrect(t *testing.T) {
	var out, errBuf bytes.Buffer
	code := Run([]string{"scale", "-handlers", "3", "-bound", "4", "-omit", "1", "-correct", "-json"}, &out, &errBuf)
	if code != 0 {
		t.Fatalf("expected 0 after correction measurement, got %d; stderr=%s", code, errBuf.String())
	}
	var payload map[string]json.RawMessage
	if err := json.Unmarshal(out.Bytes(), &payload); err != nil {
		t.Fatalf("bad JSON: %v", err)
	}
	if _, ok := payload["reproof"]; !ok {
		t.Fatalf("expected reproof stats in scale -correct output")
	}
}

// ---------------------------------------------------------------------------
// helpers
// ---------------------------------------------------------------------------

func mustJSON(t *testing.T, v any) []byte {
	t.Helper()
	b, err := json.MarshalIndent(v, "", "  ")
	if err != nil {
		t.Fatalf("marshal: %v", err)
	}
	return b
}

func writeTemp(t *testing.T, name string, data []byte) string {
	t.Helper()
	path := t.TempDir() + "/" + name
	if err := os.WriteFile(path, data, 0o644); err != nil {
		t.Fatalf("write %s: %v", name, err)
	}
	return path
}

func goodManifestJSON() *Manifest {
	pb := NewProg()
	pb.Proc("main")
	pb.Entry("only")
	pb.Block("main", "only")
	pb.Publish("out", Const(0))
	return pb.Manifest()
}

// Every bundled example, written to disk and read back through the strict
// decoder, must still produce its expected verdict. This is an end-to-end
// JSON round-trip over the same fixtures the CLI exposes.
func TestExamplesEmitRoundTrip(t *testing.T) {
	dir := t.TempDir()
	paths, err := EmitExamples(dir, func(p string, d []byte) error { return os.WriteFile(p, d, 0o644) })
	if err != nil {
		t.Fatalf("emit: %v", err)
	}
	if len(paths) != 2*len(Examples()) {
		t.Fatalf("expected %d files, got %d", 2*len(Examples()), len(paths))
	}
	for _, ex := range Examples() {
		md, err := os.ReadFile(dir + "/" + ex.Name + ".manifest.json")
		if err != nil {
			t.Fatalf("read manifest %s: %v", ex.Name, err)
		}
		cd, err := os.ReadFile(dir + "/" + ex.Name + ".cert.json")
		if err != nil {
			t.Fatalf("read cert %s: %v", ex.Name, err)
		}
		res, err := CheckFiles(md, cd)
		if err != nil {
			t.Fatalf("CheckFiles %s: %v", ex.Name, err)
		}
		if res.Verdict != ex.WantVerdict {
			t.Fatalf("%s: want %s, got %s", ex.Name, ex.WantVerdict, res.Verdict)
		}
	}
}

// The producer's own public claim is checked, not trusted: a claim that is not
// entailed by the block's invariant at the publish must be refuted.
func TestPublicClaimIsChecked(t *testing.T) {
	pb := NewProg()
	pb.Proc("main")
	pb.Globals("x")
	pb.Entry("e")
	pb.Block("main", "e")
	pb.Publish("out", Var("x"))
	m := pb.Manifest()
	p, err := LoadProgram(m)
	if err != nil {
		t.Fatal(err)
	}
	// Invariant says only x <= 5, but the producer claims x == 3 at the publish.
	// That claim is not entailed, so it is refuted.
	cert := &Certificate{
		Invariants:      []Invariant{{Block: "e", At: 0, Claims: []Claim{AtMost("x", 5)}}},
		PublishedPublic: []PublicClaim{{At: 1, Claims: []Claim{Range("x", 3, 3)}}},
	}
	res := Check(p, cert, nil)
	if res.Verdict != VerdictViolation {
		t.Fatalf("expected violation for unentailed public claim, got %s", res.Verdict)
	}
}
