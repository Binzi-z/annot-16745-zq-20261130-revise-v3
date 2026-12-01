package gate

// Abstract domain: integer intervals plus finite tag sets.
//
// The domain is sound (every concrete value is contained in the abstraction)
// and cheap to decide. It is intentionally non-relational: each variable is
// boxed independently. The certificate may be more precise than the domain,
// but every certificate claim must be entailed by the domain's transfer of the
// claimed assumption, so correctness never depends on domain cleverness.
//
// Intervals may be unbounded on either side. Arithmetic saturates at int64
// extremes rather than wrapping, so an over-approximation never accidentally
// shrinks (which would be unsound). Saturation is monotone in the containment
// order, which is all soundness needs.

import (
	"fmt"
	"math"
	"sort"
	"strconv"
	"strings"
)

// Interval is a (possibly unbounded) integer interval. The empty interval is
// HasLo && HasHi && Lo > Hi and denotes unreachability.
type Interval struct {
	HasLo bool
	HasHi bool
	Lo    int64
	Hi    int64
}

func TopInterval() Interval          { return Interval{} }
func PointInterval(v int64) Interval { return Interval{HasLo: true, HasHi: true, Lo: v, Hi: v} }

func BoundInterval(lo, hi int64) Interval {
	if lo > hi {
		return EmptyInterval()
	}
	return Interval{HasLo: true, HasHi: true, Lo: lo, Hi: hi}
}

func EmptyInterval() Interval { return Interval{HasLo: true, HasHi: true, Lo: 1, Hi: 0} }

func (iv Interval) IsEmpty() bool { return iv.HasLo && iv.HasHi && iv.Lo > iv.Hi }
func (iv Interval) IsTop() bool   { return !iv.HasLo && !iv.HasHi }

func (iv Interval) Contains(v int64) bool {
	if iv.IsEmpty() {
		return false
	}
	if iv.HasLo && v < iv.Lo {
		return false
	}
	if iv.HasHi && v > iv.Hi {
		return false
	}
	return true
}

// ContainsInterval reports iv ⊇ other.
func (iv Interval) ContainsInterval(other Interval) bool {
	if other.IsEmpty() {
		return true
	}
	if iv.IsEmpty() {
		return false
	}
	if iv.HasLo && (!other.HasLo || other.Lo < iv.Lo) {
		return false
	}
	if iv.HasHi && (!other.HasHi || other.Hi > iv.Hi) {
		return false
	}
	return true
}

func (iv Interval) Intersect(other Interval) Interval {
	out := Interval{}
	if iv.HasLo || other.HasLo {
		out.HasLo = true
		switch {
		case iv.HasLo && other.HasLo:
			out.Lo = maxI64(iv.Lo, other.Lo)
		case iv.HasLo:
			out.Lo = iv.Lo
		default:
			out.Lo = other.Lo
		}
	}
	if iv.HasHi || other.HasHi {
		out.HasHi = true
		switch {
		case iv.HasHi && other.HasHi:
			out.Hi = minI64(iv.Hi, other.Hi)
		case iv.HasHi:
			out.Hi = iv.Hi
		default:
			out.Hi = other.Hi
		}
	}
	return out
}

// Hull is the least interval containing both. Used at control-flow joins.
func (iv Interval) Hull(other Interval) Interval {
	if iv.IsEmpty() {
		return other
	}
	if other.IsEmpty() {
		return iv
	}
	out := Interval{}
	if iv.HasLo && other.HasLo {
		out.HasLo = true
		out.Lo = minI64(iv.Lo, other.Lo)
	}
	if iv.HasHi && other.HasHi {
		out.HasHi = true
		out.Hi = maxI64(iv.Hi, other.Hi)
	}
	return out
}

func (iv Interval) Add(other Interval) Interval {
	if iv.IsEmpty() || other.IsEmpty() {
		return EmptyInterval()
	}
	out := Interval{}
	if iv.HasLo && other.HasLo {
		out.HasLo = true
		out.Lo = satAdd(iv.Lo, other.Lo)
	}
	if iv.HasHi && other.HasHi {
		out.HasHi = true
		out.Hi = satAdd(iv.Hi, other.Hi)
	}
	return out
}

func (iv Interval) Sub(other Interval) Interval {
	if iv.IsEmpty() || other.IsEmpty() {
		return EmptyInterval()
	}
	out := Interval{}
	if iv.HasLo && other.HasHi {
		out.HasLo = true
		out.Lo = satSub(iv.Lo, other.Hi)
	}
	if iv.HasHi && other.HasLo {
		out.HasHi = true
		out.Hi = satSub(iv.Hi, other.Lo)
	}
	return out
}

// Scale returns c*iv, swapping bounds for negative c.
func (iv Interval) Scale(c int64) Interval {
	if iv.IsEmpty() {
		return EmptyInterval()
	}
	if c == 0 {
		return PointInterval(0)
	}
	out := Interval{}
	loBound, hasLo := iv.Lo, iv.HasLo
	hiBound, hasHi := iv.Hi, iv.HasHi
	if c < 0 {
		loBound, hasLo, hiBound, hasHi = hiBound, hasHi, loBound, hasLo
	}
	if hasLo {
		out.HasLo = true
		out.Lo = satMul(loBound, c)
	}
	if hasHi {
		out.HasHi = true
		out.Hi = satMul(hiBound, c)
	}
	return out
}

// Mul is exact when either operand is a singleton, otherwise Top. Degrading to
// Top is a sound over-approximation; the alternative (multiplying endpoints)
// is unsound when either interval straddles zero.
func (iv Interval) Mul(other Interval) Interval {
	if iv.IsEmpty() || other.IsEmpty() {
		return EmptyInterval()
	}
	if iv.HasLo && iv.HasHi && iv.Lo == iv.Hi {
		return other.Scale(iv.Lo)
	}
	if other.HasLo && other.HasHi && other.Lo == other.Hi {
		return iv.Scale(other.Lo)
	}
	return TopInterval()
}

func (iv Interval) Max(other Interval) Interval {
	if iv.IsEmpty() {
		return other
	}
	if other.IsEmpty() {
		return iv
	}
	out := Interval{}
	switch {
	case iv.HasLo && other.HasLo:
		out.HasLo, out.Lo = true, maxI64(iv.Lo, other.Lo)
	case iv.HasLo:
		out.HasLo, out.Lo = true, iv.Lo
	case other.HasLo:
		out.HasLo, out.Lo = true, other.Lo
	}
	if iv.HasHi && other.HasHi {
		out.HasHi, out.Hi = true, maxI64(iv.Hi, other.Hi)
	}
	return out
}

func (iv Interval) Min(other Interval) Interval {
	if iv.IsEmpty() {
		return other
	}
	if other.IsEmpty() {
		return iv
	}
	out := Interval{}
	switch {
	case iv.HasHi && other.HasHi:
		out.HasHi, out.Hi = true, minI64(iv.Hi, other.Hi)
	case iv.HasHi:
		out.HasHi, out.Hi = true, iv.Hi
	case other.HasHi:
		out.HasHi, out.Hi = true, other.Hi
	}
	if iv.HasLo && other.HasLo {
		out.HasLo, out.Lo = true, minI64(iv.Lo, other.Lo)
	}
	return out
}

func (iv Interval) RefineLT(k int64) Interval {
	if iv.IsEmpty() || k == math.MinInt64 {
		if iv.IsEmpty() {
			return iv
		}
		return EmptyInterval()
	}
	return iv.Intersect(BoundInterval(math.MinInt64, k-1))
}

func (iv Interval) RefineLE(k int64) Interval {
	return iv.Intersect(BoundInterval(math.MinInt64, k))
}

func (iv Interval) RefineGT(k int64) Interval {
	if iv.IsEmpty() || k == math.MaxInt64 {
		if iv.IsEmpty() {
			return iv
		}
		return EmptyInterval()
	}
	return iv.Intersect(BoundInterval(k+1, math.MaxInt64))
}

func (iv Interval) RefineGE(k int64) Interval {
	return iv.Intersect(BoundInterval(k, math.MaxInt64))
}

func (iv Interval) RefineEQ(k int64) Interval { return iv.Intersect(PointInterval(k)) }

// RefineNE cannot represent a hole. It is exact for a singleton and otherwise
// keeps the (sound) over-approximation.
func (iv Interval) RefineNE(k int64) Interval {
	if iv.HasLo && iv.HasHi && iv.Lo == k && iv.Hi == k {
		return EmptyInterval()
	}
	return iv
}

func (iv Interval) String() string {
	if iv.IsEmpty() {
		return "⊥"
	}
	lo, hi := "-∞", "+∞"
	if iv.HasLo {
		lo = strconv.FormatInt(iv.Lo, 10)
	}
	if iv.HasHi {
		hi = strconv.FormatInt(iv.Hi, 10)
	}
	return "[" + lo + "," + hi + "]"
}

// ---------------------------------------------------------------------------
// Tag sets
// ---------------------------------------------------------------------------

// TagSet is a finite set of labels. The zero value is the empty ("clean") set.
type TagSet struct {
	m map[string]struct{}
}

func EmptyTagSet() TagSet { return TagSet{} }

func SingletonTagSet(label string) TagSet {
	return TagSet{m: map[string]struct{}{label: {}}}
}

func TagSetOf(labels []string) TagSet {
	if len(labels) == 0 {
		return TagSet{}
	}
	m := make(map[string]struct{}, len(labels))
	for _, l := range labels {
		m[l] = struct{}{}
	}
	return TagSet{m: m}
}

func (t TagSet) Clone() TagSet {
	if len(t.m) == 0 {
		return TagSet{}
	}
	m := make(map[string]struct{}, len(t.m))
	for k := range t.m {
		m[k] = struct{}{}
	}
	return TagSet{m: m}
}

func (t TagSet) Union(other TagSet) TagSet {
	if len(t.m) == 0 {
		return other.Clone()
	}
	if len(other.m) == 0 {
		return t.Clone()
	}
	m := make(map[string]struct{}, len(t.m)+len(other.m))
	for k := range t.m {
		m[k] = struct{}{}
	}
	for k := range other.m {
		m[k] = struct{}{}
	}
	return TagSet{m: m}
}

func (t TagSet) Intersects(other TagSet) bool {
	for k := range t.m {
		if _, ok := other.m[k]; ok {
			return true
		}
	}
	return false
}

// SubsetOf reports t ⊆ other.
func (t TagSet) SubsetOf(other TagSet) bool {
	for k := range t.m {
		if _, ok := other.m[k]; !ok {
			return false
		}
	}
	return true
}

func (t TagSet) Contains(label string) bool {
	_, ok := t.m[label]
	return ok
}

func (t TagSet) Len() int { return len(t.m) }

func (t TagSet) Sorted() []string {
	out := make([]string, 0, len(t.m))
	for k := range t.m {
		out = append(out, k)
	}
	sort.Strings(out)
	return out
}

// Key is a canonical, collision-free encoding used for proof memoisation.
func (t TagSet) Key() string {
	var b strings.Builder
	for _, l := range t.Sorted() {
		fmt.Fprintf(&b, "%d:%s", len(l), l)
	}
	return b.String()
}

func (t TagSet) String() string { return "{" + strings.Join(t.Sorted(), ",") + "}" }

// ---------------------------------------------------------------------------
// Abstract values and states
// ---------------------------------------------------------------------------

type AbsVal struct {
	Interval Interval
	Tags     TagSet
}

func TopVal(universe TagSet) AbsVal { return AbsVal{Interval: TopInterval(), Tags: universe.Clone()} }
func ConstVal(v int64) AbsVal       { return AbsVal{Interval: PointInterval(v), Tags: EmptyTagSet()} }

func (a AbsVal) Join(b AbsVal) AbsVal {
	return AbsVal{Interval: a.Interval.Hull(b.Interval), Tags: a.Tags.Union(b.Tags)}
}

func (a AbsVal) String() string {
	return fmt.Sprintf("interval=%s tags=%s", a.Interval, a.Tags)
}

// Key encodes an abstract value canonically.
func (a AbsVal) Key() string {
	lo := "-"
	if a.Interval.HasLo {
		lo = strconv.FormatInt(a.Interval.Lo, 10)
	}
	hi := "-"
	if a.Interval.HasHi {
		hi = strconv.FormatInt(a.Interval.Hi, 10)
	}
	return lo + ":" + hi + "|" + a.Tags.Key()
}

// AbsState maps qualified variable names to abstract values.
type AbsState struct {
	Vals     map[string]AbsVal
	Universe TagSet // labels that "unknown" provenance may carry
}

func NewAbsState(universe TagSet) AbsState {
	return AbsState{Vals: map[string]AbsVal{}, Universe: universe.Clone()}
}

func (s AbsState) Clone() AbsState {
	out := AbsState{Vals: make(map[string]AbsVal, len(s.Vals)), Universe: s.Universe.Clone()}
	for k, v := range s.Vals {
		out.Vals[k] = v
	}
	return out
}

// Get returns Top (value unconstrained, provenance unknown) for a variable the
// state does not track. Returning clean tags here would be unsound.
func (s AbsState) Get(name string) AbsVal {
	if v, ok := s.Vals[name]; ok {
		return v
	}
	return TopVal(s.Universe)
}

func (s AbsState) Set(name string, v AbsVal) { s.Vals[name] = v }

func (s AbsState) IsBottom() bool {
	for _, v := range s.Vals {
		if v.Interval.IsEmpty() {
			return true
		}
	}
	return false
}

// Join is the least upper bound of two states. A variable present on only one
// side is joined with Top, because that path leaves it unconstrained.
func (s AbsState) Join(other AbsState) AbsState {
	if s.IsBottom() {
		return other.Clone()
	}
	if other.IsBottom() {
		return s.Clone()
	}
	out := NewAbsState(s.Universe)
	seen := map[string]struct{}{}
	for k := range s.Vals {
		seen[k] = struct{}{}
	}
	for k := range other.Vals {
		seen[k] = struct{}{}
	}
	for k := range seen {
		a, aok := s.Vals[k]
		b, bok := other.Vals[k]
		switch {
		case aok && bok:
			out.Vals[k] = a.Join(b)
		case aok:
			out.Vals[k] = a.Join(TopVal(s.Universe))
		default:
			out.Vals[k] = b.Join(TopVal(s.Universe))
		}
	}
	return out
}

// Key encodes the whole state canonically for memoisation.
func (s AbsState) Key() string {
	keys := make([]string, 0, len(s.Vals))
	for k := range s.Vals {
		keys = append(keys, k)
	}
	sort.Strings(keys)
	var b strings.Builder
	for _, k := range keys {
		fmt.Fprintf(&b, "%d:%s=%s;", len(k), k, s.Vals[k].Key())
	}
	return b.String()
}

// MeetsClaim reports whether state s entails a one-variable claim.
func (s AbsState) MeetsClaim(varname string, c Claim) (bool, string) {
	v := s.Get(varname)
	if v.Interval.IsEmpty() {
		return true, ""
	}
	if c.Lo != nil {
		if !v.Interval.HasLo || v.Interval.Lo < *c.Lo {
			return false, fmt.Sprintf("lower bound: state %s is not ≥ %d", v.Interval, *c.Lo)
		}
	}
	if c.Hi != nil {
		if !v.Interval.HasHi || v.Interval.Hi > *c.Hi {
			return false, fmt.Sprintf("upper bound: state %s is not ≤ %d", v.Interval, *c.Hi)
		}
	}
	if c.Tags != nil {
		allowed := TagSetOf(*c.Tags)
		if !v.Tags.SubsetOf(allowed) {
			return false, fmt.Sprintf("tags: state %s is not ⊆ %s", v.Tags, allowed)
		}
	}
	return true, ""
}

// AssumesClaim narrows a state by a claim. A claim that says nothing about
// tags leaves provenance unknown (the full universe): silence in an untrusted
// certificate is not evidence of cleanliness.
func (s AbsState) AssumesClaim(varname string, c Claim) AbsState {
	out := s.Clone()
	v := out.Get(varname)
	if c.Lo != nil {
		v.Interval = v.Interval.RefineGE(*c.Lo)
	}
	if c.Hi != nil {
		v.Interval = v.Interval.RefineLE(*c.Hi)
	}
	if c.Tags != nil {
		v.Tags = TagSetOf(*c.Tags)
	} else {
		v.Tags = out.Universe.Clone()
	}
	out.Vals[varname] = v
	return out
}

// ---------------------------------------------------------------------------
// Saturation helpers
// ---------------------------------------------------------------------------

func satAdd(a, b int64) int64 {
	if b > 0 && a > math.MaxInt64-b {
		return math.MaxInt64
	}
	if b < 0 && a < math.MinInt64-b {
		return math.MinInt64
	}
	return a + b
}

func satSub(a, b int64) int64 {
	if b < 0 && a > math.MaxInt64+b {
		return math.MaxInt64
	}
	if b > 0 && a < math.MinInt64+b {
		return math.MinInt64
	}
	return a - b
}

func satMul(a, b int64) int64 {
	if a == 0 || b == 0 {
		return 0
	}
	if a == -1 && b == math.MinInt64 {
		return math.MaxInt64
	}
	if b == -1 && a == math.MinInt64 {
		return math.MaxInt64
	}
	p := a * b
	if p/b != a {
		if (a > 0) == (b > 0) {
			return math.MaxInt64
		}
		return math.MinInt64
	}
	return p
}

func minI64(a, b int64) int64 {
	if a < b {
		return a
	}
	return b
}

func maxI64(a, b int64) int64 {
	if a > b {
		return a
	}
	return b
}
