package gate

// CLI entry point. The build gate runs this over a manifest and an untrusted
// certificate. It is deliberately small: read two files, check, print a report.
//
// Usage:
//
//	gate check -manifest m.json -cert c.json [-json]
//	gate scale -handlers N [-bound B] [-leak K] [-omit K] [-correct] [-json]
//
// "scale" generates the multi-subprocedure example, checks it, and (with
// -correct) replays a corrected certificate to measure re-proofed nodes.

import (
	"encoding/json"
	"flag"
	"fmt"
	"io"
	"os"
)

// Run executes the CLI and returns a process exit code. It is separated from
// main so tests can drive it.
func Run(args []string, stdout, stderr io.Writer) int {
	if len(args) < 1 {
		fmt.Fprintln(stderr, "usage: gate <check|scale> [flags]")
		return 2
	}
	switch args[0] {
	case "check":
		return runCheck(args[1:], stdout, stderr)
	case "scale":
		return runScale(args[1:], stdout, stderr)
	case "examples":
		return runExamples(args[1:], stdout, stderr)
	default:
		fmt.Fprintf(stderr, "unknown command %q\n", args[0])
		return 2
	}
}

// runExamples checks every bundled example and reports the expected vs. actual
// verdict. With -emit DIR it also writes the manifests and certificates.
func runExamples(args []string, stdout, stderr io.Writer) int {
	fs := flag.NewFlagSet("examples", flag.ContinueOnError)
	fs.SetOutput(stderr)
	emitDir := fs.String("emit", "", "directory to write example JSON into")
	asJSON := fs.Bool("json", false, "emit machine-readable JSON")
	if err := fs.Parse(args); err != nil {
		return 2
	}
	if *emitDir != "" {
		paths, err := EmitExamples(*emitDir, func(p string, d []byte) error { return os.WriteFile(p, d, 0o644) })
		if err != nil {
			fmt.Fprintf(stderr, "emit: %v\n", err)
			return 2
		}
		if !*asJSON {
			for _, p := range paths {
				fmt.Fprintln(stdout, p)
			}
		}
	}
	type summary struct {
		Name     string  `json:"name"`
		Want     Verdict `json:"want"`
		Got      Verdict `json:"got"`
		Pass     bool    `json:"pass"`
		Expanded string  `json:"description"`
	}
	var results []summary
	failures := 0
	for _, ex := range Examples() {
		p, err := LoadProgram(ex.Manifest)
		if err != nil {
			fmt.Fprintf(stderr, "example %q has an invalid manifest: %v\n", ex.Name, err)
			return 2
		}
		res := Check(p, ex.Certificate, nil)
		pass := res.Verdict == ex.WantVerdict
		if !pass {
			failures++
		}
		results = append(results, summary{Name: ex.Name, Want: ex.WantVerdict, Got: res.Verdict, Pass: pass, Expanded: ex.Description})
	}
	if *asJSON {
		enc := json.NewEncoder(stdout)
		enc.SetIndent("", "  ")
		enc.Encode(results)
	} else {
		for _, r := range results {
			mark := "PASS"
			if !r.Pass {
				mark = "FAIL"
			}
			fmt.Fprintf(stdout, "[%s] %-22s want=%-18s got=%s  (%s)\n", mark, r.Name, r.Want, r.Got, r.Expanded)
		}
	}
	if failures > 0 {
		return 1
	}
	return 0
}

func runCheck(args []string, stdout, stderr io.Writer) int {
	fs := flag.NewFlagSet("check", flag.ContinueOnError)
	fs.SetOutput(stderr)
	manifestPath := fs.String("manifest", "", "path to manifest JSON")
	certPath := fs.String("cert", "", "path to certificate JSON")
	asJSON := fs.Bool("json", false, "emit machine-readable JSON")
	if err := fs.Parse(args); err != nil {
		return 2
	}
	if *manifestPath == "" || *certPath == "" {
		fmt.Fprintln(stderr, "check requires -manifest and -cert")
		return 2
	}
	mdata, err := os.ReadFile(*manifestPath)
	if err != nil {
		fmt.Fprintf(stderr, "read manifest: %v\n", err)
		return 2
	}
	cdata, err := os.ReadFile(*certPath)
	if err != nil {
		fmt.Fprintf(stderr, "read certificate: %v\n", err)
		return 2
	}
	res, err := CheckFiles(mdata, cdata)
	if err != nil {
		fmt.Fprintf(stderr, "error: %v\n", err)
		return 1
	}
	printResult(res, *asJSON, stdout)
	if res.Verdict == VerdictOK {
		return 0
	}
	return 1
}

func runScale(args []string, stdout, stderr io.Writer) int {
	fs := flag.NewFlagSet("scale", flag.ContinueOnError)
	fs.SetOutput(stderr)
	handlers := fs.Int("handlers", 4, "number of shared handler subprocedures")
	bound := fs.Int64("bound", 8, "loop bound")
	leak := fs.Int("leak", -1, "handler index whose tag is restricted (-1 = none)")
	omit := fs.Int("omit", -1, "handler index omitted from the certificate (-1 = none)")
	correct := fs.Bool("correct", false, "replay a corrected certificate and measure re-proofed nodes")
	asJSON := fs.Bool("json", false, "emit machine-readable JSON")
	if err := fs.Parse(args); err != nil {
		return 2
	}
	spec := ScaleSpec{Handlers: *handlers, Bound: *bound}
	if *leak >= 0 {
		spec.LeakHandler = leak
	}
	if *omit >= 0 {
		spec.OmitInvariantHandler = omit
	}
	m, cert := ScaleProgram(spec)
	p, err := LoadProgram(m)
	if err != nil {
		fmt.Fprintf(stderr, "generated manifest invalid: %v\n", err)
		return 1
	}
	res := Check(p, cert, nil)
	rep := OracleReport(p)

	out := map[string]any{
		"result":      res,
		"independent": rep,
	}
	reproofMeasured := false
	if *correct && *omit >= 0 {
		fixedSpec := spec
		fixedSpec.OmitInvariantHandler = nil
		_, fixed := ScaleProgram(fixedSpec)
		resB, stats := ReproofAfterCorrection(p, cert, fixed)
		out["corrected_result"] = resB
		out["reproof"] = stats
		reproofMeasured = true
	}
	if *asJSON {
		enc := json.NewEncoder(stdout)
		enc.SetIndent("", "  ")
		enc.Encode(out)
	} else {
		printResult(res, false, stdout)
		fmt.Fprintf(stdout, "\nindependent traversal: %d iterations, %d publish site(s)\n", rep.Iterations, len(rep.Publish))
		for idx, tags := range rep.Publish {
			fmt.Fprintf(stdout, "  publish@%d tags=%v\n", idx, tags)
		}
		if c, ok := out["reproof"].(ReproofStats); ok {
			fmt.Fprintf(stdout, "\nafter correction: %d obligation(s), %d reused, %d re-proved\n", c.Cacheable, c.Reused, c.Reproved)
			if resB, ok := out["corrected_result"].(*Result); ok {
				fmt.Fprintf(stdout, "corrected verdict: %s\n", resB.Verdict)
			}
		}
	}
	// When a correction was measured, the caller asked about the *corrected*
	// certificate; its verdict is what decides the exit code.
	if reproofMeasured {
		if resB, ok := out["corrected_result"].(*Result); ok && resB.Verdict == VerdictOK {
			return 0
		}
		return 1
	}
	if res.Verdict == VerdictOK {
		return 0
	}
	return 1
}

// CheckFiles is the library entry point: strictly decode both documents and
// check. Decode failures are reported as errors distinct from a verdict.
func CheckFiles(manifestData, certData []byte) (*Result, error) {
	var m Manifest
	if err := decodeStrict(manifestData, &m); err != nil {
		return nil, fmt.Errorf("manifest: %w", err)
	}
	p, err := LoadProgram(&m)
	if err != nil {
		return nil, fmt.Errorf("manifest: %w", err)
	}
	var cert Certificate
	if err := decodeStrict(certData, &cert); err != nil {
		// A malformed certificate is an omission: no claim could be read.
		res := &Result{
			Verdict: VerdictOmission,
			First: &Obligation{
				ID:        "cert-decode",
				Kind:      KindInvariantAbsent,
				Statement: "the certificate could not be decoded, so it makes no usable safety claims",
				Status:    StatusOmitted,
				Detail:    err.Error(),
			},
			Leaks: []Leak{},
		}
		return res, nil
	}
	return Check(p, &cert, nil), nil
}

func printResult(res *Result, asJSON bool, w io.Writer) {
	if asJSON {
		enc := json.NewEncoder(w)
		enc.SetIndent("", "  ")
		enc.Encode(res)
		return
	}
	fmt.Fprintf(w, "verdict: %s\n", res.Verdict)
	if res.First != nil {
		fmt.Fprintf(w, "first failure: [%s] %s\n", res.First.Status, res.First.ID)
		fmt.Fprintf(w, "  obligation: %s\n", res.First.Statement)
		if res.First.Detail != "" {
			fmt.Fprintf(w, "  reason:     %s\n", res.First.Detail)
		}
	}
	if len(res.Leaks) > 0 {
		fmt.Fprintf(w, "independent leaks:\n")
		for _, lk := range res.Leaks {
			fmt.Fprintf(w, "  instruction %d (block %q, channel %q): restricted %v\n", lk.Index, lk.Block, lk.Channel, lk.Restricted)
		}
	}
	fmt.Fprintf(w, "obligations: %d total, %d ok\n", len(res.Obligations), countOK(res.Obligations))
	if res.Reproof.Cacheable > 0 {
		fmt.Fprintf(w, "reproof: %d cacheable, %d reused, %d re-proved\n", res.Reproof.Cacheable, res.Reproof.Reused, res.Reproof.Reproved)
	}
}

func countOK(obs []Obligation) int {
	n := 0
	for _, o := range obs {
		if o.Status == StatusOK {
			n++
		}
	}
	return n
}
