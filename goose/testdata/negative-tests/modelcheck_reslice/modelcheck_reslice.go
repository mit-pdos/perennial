package modelcheck_reslice

// A copy between elements of two slices, one declared as a reslice of the
// other and then reassigned: they need not be views of one array
// (docs/design/unsafe-memory.md, R4).

type meta struct{ a, b, c, d, e, f, g, h uint64 }

func copyElem(s, t []meta) {
	s2 := s[1:]
	s2 = t
	s[0] = s2[0] // ERROR modelcheck: copy of
}
