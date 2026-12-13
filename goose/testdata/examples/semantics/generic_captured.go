package semantics

// Type parameters named like the type that declares them, like its fields, or
// like a framework name goose writes (loc, printed Loc): goose decorates every
// type parameter's Lean binders («loc#tp»), so they capture none of them.

type capturedSelf[capturedSelf any] struct {
	x capturedSelf
}

type capturedField[a any, b any] struct {
	a a
	b b
}

func (c *capturedField[a, b]) setA(x a) {
	c.a = x
}

type capturedLoc[loc any] struct {
	p *loc
	v loc
}

func testGenericCapturedParams() bool {
	s := capturedSelf[uint64]{x: 1}
	f := capturedField[uint64, bool]{a: 2, b: true}
	f.setA(3)
	var n uint64 = 4
	l := capturedLoc[uint64]{p: &n, v: 5}
	return s.x == 1 && f.a == 3 && f.b && *l.p == 4 && l.v == 5
}

// Instantiations of a type with a decorated parameter are still told apart by
// their argument.
func testGenericCapturedParamsDistinct() bool {
	var x any = capturedSelf[uint64]{}
	_, ok1 := x.(capturedSelf[uint64])
	_, ok2 := x.(capturedSelf[bool])
	return ok1 && !ok2
}
