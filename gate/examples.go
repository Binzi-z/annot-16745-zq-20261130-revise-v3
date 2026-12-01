package gate

// Example programs, exposed through the CLI ("examples" subcommand) as JSON that
// can be fed back into "check". They double as executable documentation of the
// four failure classes and as end-to-end JSON round-trip tests.

import (
	"encoding/json"
	"fmt"
)

// Example is one named manifest/certificate pair with its expected verdict.
type Example struct {
	Name        string
	Manifest    *Manifest
	Certificate *Certificate
	WantVerdict Verdict
	Description string
}

// Examples returns the bundled example set.
func Examples() []Example {
	return []Example{
		safeLoopExample(),
		unsafeSummaryExample(),
		sameNamedLocalsExample(),
		pruneLegalExample(),
		pruneIllegalExample(),
	}
}

// safeLoopExample: a counted loop publishes a clean constant.
func safeLoopExample() Example {
	m := CountedLoop(3)
	p, err := LoadProgram(m)
	if err != nil {
		panic(err)
	}
	return Example{
		Name:        "safe-loop",
		Manifest:    m,
		Certificate: GoodLoopCert(p, 3),
		WantVerdict: VerdictOK,
		Description: "counted loop with a correct summary; publishes a clean constant",
	}
}

// unsafeSummaryExample: the same loop, but the certificate claims a bound the
// loop does not maintain (i <= 1 while it runs to 3). The program is safe; the
// *certificate* is wrong, so the verdict is a safety violation.
func unsafeSummaryExample() Example {
	m := CountedLoop(3)
	p, err := LoadProgram(m)
	if err != nil {
		panic(err)
	}
	cert := GoodLoopCert(p, 3)
	for i := range cert.Breakpoints {
		if cert.Breakpoints[i].Header == "loop" {
			cert.Breakpoints[i].Claims = []Claim{Range("i", 0, 1)}
		}
	}
	for i := range cert.Invariants {
		if cert.Invariants[i].Block == "loop" {
			cert.Invariants[i].Claims = []Claim{Range("i", 0, 1)}
		}
	}
	return Example{
		Name:        "wrong-summary",
		Manifest:    m,
		Certificate: cert,
		WantVerdict: VerdictViolation,
		Description: "certificate claims a tighter loop bound than the loop maintains",
	}
}

// sameNamedLocalsExample: two procedures each use a local "i"; the certificate
// keeps them distinct. Accepted.
func sameNamedLocalsExample() Example {
	_, p := TwoProcs(2, 5)
	return Example{
		Name:        "same-named-locals",
		Manifest:    p.M,
		Certificate: TwoProcsCert(p, 2, 5),
		WantVerdict: VerdictOK,
		Description: "two procedures share the local name i at different positions",
	}
}

// pruneLegalExample: an edge that is infeasible under the invariant is pruned;
// the prune is exactly legal.
func pruneLegalExample() Example {
	_, p := Prunable()
	return Example{
		Name:        "prune-legal",
		Manifest:    p.M,
		Certificate: PrunableCert(p),
		WantVerdict: VerdictOK,
		Description: "prune of an edge that is dead under the invariant",
	}
}

// pruneIllegalExample: pruning a live edge hides a path; rejected.
func pruneIllegalExample() Example {
	_, p := Prunable()
	cert := PrunableCert(p)
	cert.Pruned = []Prune{{From: "check", To: "cold", Guard: "false"}}
	return Example{
		Name:        "prune-illegal",
		Manifest:    p.M,
		Certificate: cert,
		WantVerdict: VerdictViolation,
		Description: "prune of a live edge that hides a path",
	}
}

// EmitExamples writes every example's manifest and certificate to dir and
// returns the file paths. It is used by the CLI and by tests.
func EmitExamples(dir string, write func(path string, data []byte) error) ([]string, error) {
	var paths []string
	for _, ex := range Examples() {
		md, err := json.MarshalIndent(ex.Manifest, "", "  ")
		if err != nil {
			return nil, err
		}
		cd, err := json.MarshalIndent(ex.Certificate, "", "  ")
		if err != nil {
			return nil, err
		}
		mp := fmt.Sprintf("%s/%s.manifest.json", dir, ex.Name)
		cp := fmt.Sprintf("%s/%s.cert.json", dir, ex.Name)
		if err := write(mp, md); err != nil {
			return nil, err
		}
		if err := write(cp, cd); err != nil {
			return nil, err
		}
		paths = append(paths, mp, cp)
	}
	return paths, nil
}
