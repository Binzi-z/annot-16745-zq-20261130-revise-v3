package gate

// intp returns a pointer to v. Test-only convenience for the optional integer
// knobs on ScaleSpec (nil means "unset", which is distinct from zero).
func intp(v int) *int { return &v }
