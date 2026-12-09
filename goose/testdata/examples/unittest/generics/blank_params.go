package generics

// Blank type parameters (`_`) in each position a type parameter is declared:
// goose names the i-th parameter of a list "_#i", so two blanks of one list
// are two binders, and each use of a parameter refers to its own position.

// BlankTwo has two blank parameters.
type BlankTwo[_ any, _ any] struct {
	X uint64
}

// BlankOne has one.
type BlankOne[_ any] struct {
	X uint64
}

// BlankMixed has blanks between named parameters, one of them a name goose
// renames (Index).
type BlankMixed[Index any, _ any, T any, _ any] struct {
	I Index
	X T
	P *T
	S []Index
	M map[uint64]T
}

// Methods whose receivers name some parameters blank, at each position.
func (m BlankMixed[_, _, _, _]) Count() uint64 {
	return uint64(len(m.S))
}

func (m *BlankMixed[I, _, T, _]) GetX() T {
	return m.X
}

func (m *BlankMixed[_, U, _, V]) SetX(x uint64) {
	m.S = nil
	_ = x
}

// A receiver may name blank what the type names, and the reverse.
func (b BlankTwo[A, _]) WithFirst() BlankTwo[A, uint64] {
	return BlankTwo[A, uint64]{X: b.X}
}

func (b *BlankOne[T]) Get() uint64 {
	return b.X
}

// BlankNonStruct is not a struct.
type BlankNonStruct[_ any, _ any] []uint64

// BlankIface is an interface.
type BlankIface[_ any, _ any] interface {
	Count() uint64
}

// BlankAnon has an anonymous struct field.
type BlankAnon[_ any, T any] struct {
	A struct {
		Y T
		Z uint64
	}
}

// BlankAlias is a generic alias with a blank parameter.
type BlankAlias[_ any, T any] = BlankMixed[T, T, T, T]

// Generic functions with blank parameters.
func blankFunc[_ any, _ any]() uint64 {
	return 1
}

func blankFuncMixed[T any, _ any, Val any](x T, v Val) T {
	_ = v
	return x
}

func useBlank() uint64 {
	b := BlankTwo[uint64, bool]{X: 1}
	b1 := BlankOne[bool]{X: 2}
	m := BlankMixed[uint64, bool, uint64, string]{X: 3}
	m.SetX(4)
	var n BlankNonStruct[bool, uint64]
	n = append(n, 5)
	var i BlankIface[bool, bool] = m
	var al BlankAlias[bool, uint64]
	a := BlankAnon[bool, uint64]{}
	a.A.Y = 6
	w := b.WithFirst()
	return w.X + b1.Get() + m.GetX() + n[0] + i.Count() + al.X + a.A.Y +
		blankFunc[bool, uint64]() + blankFuncMixed[uint64, bool, string](7, "")
}

// Blank type parameters next to blank fields, whose names ("_#i") and
// projections ("_#i'") the parameters' names must differ from.
type BlankWithBlankField[_ any] struct {
	_ uint64
	X uint64
}

type BlankWithBlankFields[A any, _ any] struct {
	a A
	_ uint64
	_ bool
}

func blankWrap[T any](x T) struct {
	_ uint64
	v T
} {
	return struct {
		_ uint64
		v T
	}{v: x}
}

type BlankWrapper[A any] struct {
	a A
}

func (q BlankWrapper[_]) Wrap() any {
	return blankWrap(q)
}

func useBlankWithBlankField() uint64 {
	t := BlankWithBlankField[bool]{X: 2}
	var u BlankWithBlankFields[uint64, bool]
	u.a = 3
	_ = BlankWrapper[bool]{}.Wrap()
	return t.X + u.a
}
