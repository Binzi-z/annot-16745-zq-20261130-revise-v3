package gate

// Concrete interpreter and exhaustive soundness harness.
//
// The checker reasons abstractly. To test that it is actually *sound* (never
// says "ok" for a program that can leak), this file provides a concrete
// interpreter and an exhaustive driver. For a program whose inputs are bounded
// to a small finite set, the driver runs every input through the interpreter
// and records the tags that reach each publish.
//
// Soundness property (asserted by the tests):
//
//	if Check == ok  then  no concrete run of any permitted input publishes a
//	                      restricted label.
//
// This is a property of the checker, independent of any certificate.

import "fmt"

// ConcreteValue is an integer with an exact set of provenance labels.
type ConcreteValue struct {
	Int  int64
	Tags map[string]struct{}
}

func (v ConcreteValue) hasTag(t string) bool { _, ok := v.Tags[t]; return ok }

func cloneTags(m map[string]struct{}) map[string]struct{} {
	out := make(map[string]struct{}, len(m))
	for k := range m {
		out[k] = struct{}{}
	}
	return out
}

// ConcreteRun records one execution.
type ConcreteRun struct {
	Inputs    map[string]int64
	Published []ConcretePublish
	Steps     int
	Halted    bool
}

type ConcretePublish struct {
	Index int
	Label string
	Value ConcreteValue
}

// ConcreteInput is one assignment of global variables (locals start at zero).
type ConcreteInput struct {
	Globals map[string]ConcreteValue
}

// Interpreter executes a program concretely with a step bound (loops are
// bounded by construction, but the bound protects against bugs).
type Interpreter struct {
	P        *Program
	MaxSteps int
}

func NewInterpreter(p *Program) *Interpreter { return &Interpreter{P: p, MaxSteps: 100000} }

// Execute runs one concrete input to completion (or step bound). It returns the
// published signals in order.
func (in *Interpreter) Execute(input ConcreteInput) (ConcreteRun, error) {
	run := ConcreteRun{Inputs: map[string]int64{}}
	env := map[string]ConcreteValue{}
	for _, g := range in.P.Globals {
		if v, ok := input.Globals[g]; ok {
			env[g] = ConcreteValue{Int: v.Int, Tags: cloneTags(v.Tags)}
		} else {
			env[g] = ConcreteValue{Int: 0, Tags: map[string]struct{}{}}
		}
		run.Inputs[g] = env[g].Int
	}
	// Procedure locals start at 0 and are clean.
	for _, pr := range in.P.M.Procs {
		for _, l := range pr.Locals {
			env[QualifiedVar(pr.ID, l)] = ConcreteValue{Int: 0, Tags: map[string]struct{}{}}
		}
	}

	block := in.P.M.Entry
	for steps := 0; ; steps++ {
		if steps >= in.MaxSteps {
			return run, fmt.Errorf("step bound %d exceeded (unbounded loop?)", in.MaxSteps)
		}
		run.Steps = steps
		b := in.P.ByID[block]
		next, halted, pubs, err := in.stepBlock(b, env)
		if err != nil {
			return run, err
		}
		run.Published = append(run.Published, pubs...)
		if halted {
			run.Halted = true
			return run, nil
		}
		block = next
	}
}

// stepBlock executes a block's straight-line body and returns the next block, or
// halted=true at a publish terminator.
func (in *Interpreter) stepBlock(b *Block, env map[string]ConcreteValue) (next string, halted bool, pubs []ConcretePublish, err error) {
	for i := b.Head; i < b.End; i++ {
		ins := in.P.M.Code[i]
		switch ins.Op {
		case OpAssign, OpTag:
			q, e := in.P.Sc.Resolve(b.ID, ins.Dest)
			if e != nil {
				return "", false, nil, e
			}
			v, e := in.eval(b.ID, ins.Expr, env)
			if e != nil {
				return "", false, nil, e
			}
			if ins.Op == OpTag {
				v.Tags[ins.Mark] = struct{}{}
			}
			env[q] = v
		case OpPublish:
			v, e := in.eval(b.ID, ins.Expr, env)
			if e != nil {
				return "", false, nil, e
			}
			pubs = append(pubs, ConcretePublish{Index: i, Label: ins.Label, Value: v})
			return "", true, pubs, nil
		case OpBranch:
			v, e := in.eval(b.ID, &Expr{Kind: "var", Var: ins.Cond.Var}, env)
			if e != nil {
				return "", false, nil, e
			}
			taken := concreteCompare(v.Int, ins.Cond.Op, ins.Cond.Int)
			if taken {
				return ins.Target, false, nil, nil
			}
			return ins.Else, false, nil, nil
		}
	}
	return "", false, nil, fmt.Errorf("block %q fell off the end", b.ID)
}

func (in *Interpreter) eval(blockID string, e *Expr, env map[string]ConcreteValue) (ConcreteValue, error) {
	switch e.Kind {
	case "const":
		return ConcreteValue{Int: e.Int, Tags: map[string]struct{}{}}, nil
	case "var":
		q, err := in.P.Sc.Resolve(blockID, e.Var)
		if err != nil {
			return ConcreteValue{}, err
		}
		v := env[q]
		return ConcreteValue{Int: v.Int, Tags: cloneTags(v.Tags)}, nil
	case "add", "sub", "mul", "join", "max", "min":
		a, err := in.eval(blockID, &e.Args[0], env)
		if err != nil {
			return ConcreteValue{}, err
		}
		b, err := in.eval(blockID, &e.Args[1], env)
		if err != nil {
			return ConcreteValue{}, err
		}
		tags := cloneTags(a.Tags)
		for k := range b.Tags {
			tags[k] = struct{}{}
		}
		var n int64
		switch e.Kind {
		case "add":
			n = a.Int + b.Int
		case "sub":
			n = a.Int - b.Int
		case "mul":
			n = a.Int * b.Int
		case "join":
			if b.Int > a.Int {
				n = b.Int
			} else {
				n = a.Int
			}
		case "max":
			if b.Int > a.Int {
				n = b.Int
			} else {
				n = a.Int
			}
		case "min":
			if b.Int < a.Int {
				n = b.Int
			} else {
				n = a.Int
			}
		}
		return ConcreteValue{Int: n, Tags: tags}, nil
	}
	return ConcreteValue{}, fmt.Errorf("unknown expr kind %q", e.Kind)
}

func concreteCompare(v int64, op string, k int64) bool {
	switch op {
	case "<":
		return v < k
	case "<=":
		return v <= k
	case ">":
		return v > k
	case ">=":
		return v >= k
	case "==":
		return v == k
	case "!=":
		return v != k
	}
	return false
}

// ExhaustiveLeaks runs the interpreter over every input in the Cartesian product
// of the given per-global integer domains (each with a fixed tag set) and
// returns every (input, publish) where a restricted label reaches the wire.
//
// Domains must be small: the product size is the product of the ranges.
func ExhaustiveLeaks(p *Program, domains map[string][]ConcreteValue) ([]ConcreteRun, error) {
	names := make([]string, 0, len(domains))
	for name := range domains {
		names = append(names, name)
	}
	// Deterministic order.
	for i := 0; i < len(names); i++ {
		for j := i + 1; j < len(names); j++ {
			if names[j] < names[i] {
				names[i], names[j] = names[j], names[i]
			}
		}
	}
	interp := NewInterpreter(p)
	var leaks []ConcreteRun
	var walk func(idx int, acc ConcreteInput) error
	walk = func(idx int, acc ConcreteInput) error {
		if idx == len(names) {
			run, err := interp.Execute(acc)
			if err != nil {
				return err
			}
			for _, pub := range run.Published {
				for _, r := range p.Restricted.Sorted() {
					if pub.Value.hasTag(r) {
						leaks = append(leaks, run)
						return nil
					}
				}
			}
			return nil
		}
		name := names[idx]
		for _, v := range domains[name] {
			if acc.Globals == nil {
				acc.Globals = map[string]ConcreteValue{}
			}
			acc.Globals[name] = v
			if err := walk(idx+1, acc); err != nil {
				return err
			}
		}
		delete(acc.Globals, name)
		return nil
	}
	if err := walk(0, ConcreteInput{Globals: map[string]ConcreteValue{}}); err != nil {
		return nil, err
	}
	return leaks, nil
}

// SoundnessVerdict cross-checks a Check result against exhaustive execution over
// the given small domains. It returns an error if the checker said "ok" but a
// concrete restricted leak exists — the one outcome that must never happen.
func SoundnessVerdict(res *Result, leaks []ConcreteRun) error {
	if res.Verdict == VerdictOK && len(leaks) > 0 {
		return fmt.Errorf("UNSOUND: checker accepted but %d concrete run(s) leak a restricted label", len(leaks))
	}
	return nil
}
