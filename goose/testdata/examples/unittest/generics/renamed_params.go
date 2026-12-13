package generics

// Type parameters named like the names goose renames with a "'" suffix
// (glang.ToIdent: primedNames and LeanShadowNames), like Lean keywords, or
// needing «» quoting, in each position a type parameter's name is printed.

// RenamedPrimed's parameters are in primedNames.
type RenamedPrimed[Index any, Slice any, W64 any, Set any] struct {
	A Index
	B Slice
	C W64
	D Set
}

// RenamedShadow's parameters are in LeanShadowNames.
type RenamedShadow[Val any, Int any, Bool any, List any] struct {
	A Val
	B Int
	C Bool
	D List
}

// RenamedKeyword's parameters are Lean keywords or need «» quoting.
type RenamedKeyword[at any, from any, Ä any] struct {
	A at
	B from
	C Ä
}

// RenamedMixed has renamed and plain parameters.
type RenamedMixed[T any, Index any, U any] struct {
	X T
	Y Index
	Z U
}

// RenamedNested applies generic types to renamed parameters, directly and
// under indirections.
type RenamedNested[Val any, Index any] struct {
	Inner RenamedMixed[Val, Index, Val]
	Ptr   *Index
	S     []Val
	M     map[uint64]Index
}

// RenamedNonStruct is a generic type that is not a struct.
type RenamedNonStruct[Index any] []Index

type useRenamedNonStruct[Val any] struct {
	x RenamedNonStruct[Val]
}

// RenamedAnonField has a field of an unnamed struct type over a renamed
// parameter.
type RenamedAnonField[Val any] struct {
	inner struct{ v Val }
}

// RenamedIface is a generic interface.
type RenamedIface[Val any] interface {
	GetX() Val
}

// The receivers name the parameters as declared, by other renamed names, and
// by plain names.
func (r RenamedMixed[T, Index, U]) GetY() Index {
	return r.Y
}

func (r RenamedMixed[Val, Int, List]) GetX() Val {
	return r.X
}

func (r *RenamedMixed[A, B, C]) SetY(b B) {
	r.Y = b
}

func renamedFunc[Val any, Index any](v Val, i Index) RenamedMixed[Val, Index, Val] {
	return RenamedMixed[Val, Index, Val]{X: v, Y: i, Z: v}
}

// renamedAnon uses an unnamed struct type over a renamed parameter.
func renamedAnon[Index any](i Index) Index {
	s := struct{ f Index }{f: i}
	return s.f
}

func useRenamed() uint64 {
	p := RenamedPrimed[uint64, bool, uint64, bool]{A: 1, C: 2}
	s := RenamedShadow[uint64, bool, uint64, bool]{A: 3, C: 4}
	k := RenamedKeyword[uint64, bool, uint64]{A: 5, C: 6}
	m := renamedFunc[uint64, bool](7, true)
	m.SetY(false)
	var n RenamedNested[uint64, bool]
	n.Inner = m
	var ns useRenamedNonStruct[uint64]
	var a RenamedAnonField[uint64]
	a.inner.v = 8
	var i RenamedIface[uint64] = m
	return p.A + p.C + s.A + s.C + k.A + k.C + i.GetX() + n.Inner.Z +
		uint64(len(ns.x)) + a.inner.v + renamedAnon[uint64](9)
}
