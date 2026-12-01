package gate

// Manifest and certificate data model.
//
// The build gate receives two independent artefacts:
//
//   * a Manifest: a finite, numbered instruction list. Every instruction is
//     one of assign / tag / branch / publish. Instructions are numbered
//     densely from zero and are quoted by number everywhere, so nothing in the
//     checker depends on textual order.
//
//   * a Certificate: produced by an untrusted component. It carries a
//     block-entry invariant per block and explicit loop breakpoints. Everything
//     in it is treated as a claim to be checked, never as a fact. A certificate
//     that is merely missing a needed claim is reported differently from one
//     that makes a false claim.
//
// Both documents are decoded strictly: unknown fields, duplicate keys and
// trailing data are errors. A malformed certificate is an omission, not a
// safety violation, because no safety claim was successfully made.

import (
	"bytes"
	"encoding/json"
	"errors"
	"fmt"
	"io"
)

// Op is the instruction kind. The task restricts the manifest to exactly four
// kinds.
type Op string

const (
	OpAssign  Op = "assign"  // dest := expr
	OpTag     Op = "tag"     // dest := expr, marked with a synthetic provenance label
	OpBranch  Op = "branch"  // if cond goto target, else goto else
	OpPublish Op = "publish" // public write of a signal expression
)

// Expr is a small checked expression language. It is deliberately tiny so the
// checker can decide its semantics exactly over the interval domain.
//
// Kinds: const, var, add, sub, mul, join, max, min.
//   - join(a,b) is a synthetic merge: the abstract value is the convex hull of
//     the operands and the tag set is their union.
type Expr struct {
	Kind string `json:"kind"`
	Int  int64  `json:"int,omitempty"`
	Var  string `json:"var,omitempty"`
	Args []Expr `json:"args,omitempty"`
}

// Cond is a branch condition. Conditions compare a variable against a
// constant, which keeps the interval refinement auditable.
type Cond struct {
	Var string `json:"var"`
	Op  string `json:"op"` // "<", "<=", ">", ">=", "==", "!="
	Int int64  `json:"int"`
}

// Instruction is one numbered manifest entry.
type Instruction struct {
	Op     Op     `json:"op"`
	Dest   string `json:"dest,omitempty"`
	Expr   *Expr  `json:"expr,omitempty"`
	Cond   *Cond  `json:"cond,omitempty"`
	Target string `json:"target,omitempty"` // taken branch destination (block id)
	Else   string `json:"else,omitempty"`   // untaken destination; empty = fall through / halt
	Mark   string `json:"mark,omitempty"`   // synthetic label for OpTag
	Label  string `json:"label,omitempty"`  // public channel name for OpPublish
}

// Procedure groups the blocks of one subprocedure and declares that
// subprocedure's local variables. Two procedures may each declare a local with
// the same name; they are different variables. Locals are per procedure, not
// per block, so a loop spread across several blocks shares one variable.
type Procedure struct {
	ID     string   `json:"id"`
	Locals []string `json:"locals,omitempty"`
}

// Block is a maximal straight-line run ending in a branch or publish. Blocks
// delimit the granularity of per-block invariants. A block belongs to exactly
// one procedure; locals named in that procedure are visible in all of its
// blocks and nowhere else.
type Block struct {
	ID   string `json:"id"`
	Proc string `json:"proc"`
	Head int    `json:"head"` // first instruction index
	End  int    `json:"end"`  // exclusive instruction bound
}

// InputSpec constrains the initial value of one variable. Variables not listed
// start at the top of the domain: every integer and unknown provenance. Tags
// nil means "provenance unknown" (may carry any restricted label); a non-nil
// empty slice means "clean". Lo/Hi nil mean unbounded.
type InputSpec struct {
	Var  string    `json:"var"`
	Lo   *int64    `json:"lo,omitempty"`
	Hi   *int64    `json:"hi,omitempty"`
	Tags *[]string `json:"tags,omitempty"`
}

// Manifest is the full finite program.
type Manifest struct {
	Vars []string `json:"vars"` // global variables
	// Restricted names the labels that must never reach a public point.
	Restricted []string      `json:"restricted"`
	Inputs     []InputSpec   `json:"inputs,omitempty"`
	Procs      []Procedure   `json:"procs"`
	Blocks     []Block       `json:"blocks"`
	Code       []Instruction `json:"code"`
	Entry      string        `json:"entry"`
}

// QualifiedVar is the canonical identity of a variable. Globals keep their
// name; procedure locals are namespaced as "proc.name". Validation forbids '.'
// in both names, so this encoding is unambiguous. The checker never keys state
// on an unqualified string when a position is known.
func QualifiedVar(procID, name string) string {
	if procID == "" {
		return name
	}
	return procID + "." + name
}

// ---------------------------------------------------------------------------
// Certificate (untrusted)
// ---------------------------------------------------------------------------

// Claim is one asserted abstract-state predicate. Claims are intentionally
// simple so each can be independently reviewed by a human or a second tool:
// "var in [Lo,Hi]" (each side optional) and "var may carry tags ⊆ Tags".
// A nil Tags pointer means "no tag constraint"; a non-nil pointer to an empty
// slice means "must be clean". Using a pointer keeps the clean constraint
// distinct from "unspecified" across JSON round-trips.
type Claim struct {
	Var  string    `json:"var"`
	Lo   *int64    `json:"lo,omitempty"`
	Hi   *int64    `json:"hi,omitempty"`
	Tags *[]string `json:"tags,omitempty"`
}

// Invariant is the annotation attached to a block entry.
type Invariant struct {
	Block  string  `json:"block"`
	At     int     `json:"at"` // must equal Block.Head; prevents stale annotations
	Claims []Claim `json:"claims"`
}

// Breakpoint is a loop breakpoint: a header block plus the invariant that must
// hold every time the header is reached, including on the back edge.
type Breakpoint struct {
	Header string  `json:"header"` // block id of the loop header
	At     int     `json:"at"`     // instruction index of the header
	Claims []Claim `json:"claims"`
}

// PublicClaim is the producer's assertion about one publish site.
type PublicClaim struct {
	At     int     `json:"at"` // publish instruction index
	Claims []Claim `json:"claims"`
}

// Prune declares a control-flow edge the producer claims is infeasible. The
// checker verifies each declaration; pruning a feasible edge is illegal.
type Prune struct {
	From  string `json:"from"`
	To    string `json:"to"`
	Guard string `json:"guard"` // "true", "false" or "fall"
}

// Certificate is the untrusted proof object.
type Certificate struct {
	Invariants      []Invariant   `json:"invariants"`
	Breakpoints     []Breakpoint  `json:"breakpoints,omitempty"`
	PublishedPublic []PublicClaim `json:"published_public,omitempty"`
	Pruned          []Prune       `json:"pruned,omitempty"`
}

// ---------------------------------------------------------------------------
// Strict decoding
// ---------------------------------------------------------------------------

// decodeStrict decodes exactly one JSON value and rejects unknown fields,
// duplicate object keys and trailing bytes. Duplicate-key rejection matters
// because a certificate is untrusted: a producer must not be able to smuggle
// two values for one key past a naive decoder.
func decodeStrict(data []byte, dst any) error {
	if err := rejectDuplicateKeys(data); err != nil {
		return err
	}
	dec := json.NewDecoder(bytes.NewReader(data))
	dec.DisallowUnknownFields()
	if err := dec.Decode(dst); err != nil {
		return err
	}
	var extra any
	if err := dec.Decode(&extra); err != io.EOF {
		if err == nil {
			return errors.New("trailing JSON value after top-level object")
		}
		return fmt.Errorf("trailing data: %w", err)
	}
	return nil
}

// rejectDuplicateKeys decodes the JSON token stream recursively and errors if
// any object repeats a key. It does not build the document; it only audits keys,
// which a stricter check needs because a duplicate key would otherwise let a
// producer silently override an earlier value.
func rejectDuplicateKeys(data []byte) error {
	dec := json.NewDecoder(bytes.NewReader(data))
	if err := auditValue(dec); err != nil {
		return err
	}
	// Exactly one top-level value is permitted.
	var extra any
	if err := dec.Decode(&extra); err != io.EOF {
		if err == nil {
			return errors.New("trailing JSON value after top-level object")
		}
		return fmt.Errorf("trailing data: %w", err)
	}
	return nil
}

// auditValue consumes one complete JSON value from dec and audits object keys.
func auditValue(dec *json.Decoder) error {
	tok, err := dec.Token()
	if err != nil {
		return err
	}
	delim, ok := tok.(json.Delim)
	if !ok {
		return nil // scalar
	}
	switch delim {
	case '{':
		seen := map[string]struct{}{}
		for dec.More() {
			ktok, err := dec.Token()
			if err != nil {
				return err
			}
			key, ok := ktok.(string)
			if !ok {
				return fmt.Errorf("object key is not a string: %v", ktok)
			}
			if _, dup := seen[key]; dup {
				return fmt.Errorf("duplicate object key %q", key)
			}
			seen[key] = struct{}{}
			if err := auditValue(dec); err != nil {
				return err
			}
		}
		if _, err := dec.Token(); err != nil { // consume '}'
			return err
		}
	case '[':
		for dec.More() {
			if err := auditValue(dec); err != nil {
				return err
			}
		}
		if _, err := dec.Token(); err != nil { // consume ']'
			return err
		}
	default:
		return fmt.Errorf("unexpected delimiter %q", delim)
	}
	return nil
}
