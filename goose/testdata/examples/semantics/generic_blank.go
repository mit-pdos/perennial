package semantics

// Blank type parameters: each is a parameter of its own, whatever names its
// declaration or a method's receiver gives it.

type blankParams[_ any, _ any] struct {
	x uint64
}

// a blank parameter beside a blank field
type blankParamField[_ any] struct {
	_ uint64
	x uint64
}

type blankPair[A any, B any] struct {
	a A
	b B
}

// asAny's receiver names both parameters blank; the value it returns has the
// receiver's type, both arguments in order.
func (p blankPair[_, _]) asAny() any {
	return p
}

func (p blankPair[A, _]) first() A {
	return p.a
}

func blankFirst[T any, _ any](x T) any {
	return blankPair[T, uint64]{a: x}
}

func testGenericBlankParams() bool {
	b := blankParams[uint64, bool]{x: 3}
	p := blankPair[uint64, bool]{a: 4, b: true}
	f := blankParamField[bool]{x: 5}
	f.x++
	return b.x == 3 && p.first() == 4 && f.x == 6
}

// Instantiations that differ only in a blank parameter are different types.
func testGenericBlankParamsDistinct() bool {
	var x any = blankParams[uint64, bool]{}
	_, ok1 := x.(blankParams[uint64, bool])
	_, ok2 := x.(blankParams[bool, bool])
	_, ok3 := x.(blankParams[uint64, uint64])
	return ok1 && !ok2 && !ok3
}

// A method with blank receiver parameters, and a generic function with a
// blank parameter, keep each argument at its position.
func testGenericBlankReceiver() bool {
	x := blankPair[uint64, bool]{}.asAny()
	_, ok1 := x.(blankPair[uint64, bool])
	_, ok2 := x.(blankPair[bool, bool])
	_, ok3 := x.(blankPair[uint64, uint64])
	y := blankFirst[bool, uint64](true)
	_, ok4 := y.(blankPair[bool, uint64])
	return ok1 && !ok2 && !ok3 && ok4
}
