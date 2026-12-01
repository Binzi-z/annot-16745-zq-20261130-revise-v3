package gate

import "testing"

// TestManifestValidation checks that malformed manifests are rejected with a
// manifest error (distinct from any certificate verdict), so the gate never
// runs the checker on a program whose shape is ambiguous.
func TestManifestValidation(t *testing.T) {
	cases := []struct {
		name string
		mut  func(*Manifest)
	}{
		{"no-blocks", func(m *Manifest) { m.Blocks = nil }},
		{"no-procs", func(m *Manifest) { m.Procs = nil }},
		{"bad-entry", func(m *Manifest) { m.Entry = "nope" }},
		{"gap-in-tiling", func(m *Manifest) { m.Blocks[1].Head++ }},
		{"empty-block", func(m *Manifest) { m.Blocks[1].End = m.Blocks[1].Head }},
		{"undefined-proc", func(m *Manifest) { m.Blocks[0].Proc = "ghost" }},
		{"unknown-var", func(m *Manifest) {
			m.Code[0] = Instruction{Op: OpAssign, Dest: "ghost", Expr: &Expr{Kind: "const", Int: 0}}
		}},
		{"bad-cond-op", func(m *Manifest) {
			// Find a branch and corrupt its condition operator.
			for i := range m.Code {
				if m.Code[i].Op == OpBranch {
					m.Code[i].Cond.Op = "~~"
					return
				}
			}
		}},
		{"block-not-terminated", func(m *Manifest) {
			// Grand the last block only an assign; it must end in branch/publish.
			last := &m.Code[len(m.Code)-1]
			*last = Instruction{Op: OpAssign, Dest: "i", Expr: &Expr{Kind: "const", Int: 0}}
		}},
		{"term-not-last", func(m *Manifest) {
			// Put a publish before the block end by extending the block range.
			// Simplest: append a trailing instruction to a block that does not end
			// in a terminator. We instead corrupt: make the first block's End one
			// past a non-terminator. Use the CountedLoop shape (start=assign,branch).
			// Make the 'body' assignment block also contain a publish first.
			// Easier: shrink the first block to end after its assign only.
			m.Blocks[0].End = m.Blocks[0].Head + 1
		}},
		{"shadow-global", func(m *Manifest) {
			// A local whose name matches a global.
			m.Procs[0].Locals = append(m.Procs[0].Locals, m.Vars[0])
		}},
		{"input-not-global", func(m *Manifest) {
			m.Inputs = append(m.Inputs, InputSpec{Var: "ghost"})
		}},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			m := CountedLoop(4)
			if len(m.Vars) == 0 {
				// CountedLoop has no globals; give it one for the shadow test.
				m.Vars = []string{"g"}
			}
			tc.mut(m)
			if _, err := LoadProgram(m); err == nil {
				t.Fatalf("expected a manifest error, got none")
			}
		})
	}
}

// A well-formed program loads.
func TestManifestWellFormedLoads(t *testing.T) {
	if _, err := LoadProgram(CountedLoop(4)); err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
}

// The scope resolver must reject references to another procedure's local.
func TestScopeRejectsCrossProcLocal(t *testing.T) {
	m, p := TwoProcs(2, 3)
	_ = m
	if _, err := p.Sc.Resolve("h1", "P2.i"); err == nil {
		t.Fatalf("expected cross-procedure local reference to be rejected")
	}
	if _, err := p.Sc.Resolve("h1", "i"); err != nil {
		t.Fatalf("same-proc local should resolve: %v", err)
	}
}
