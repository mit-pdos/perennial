package semantics

type Type int64

type IntOrString struct {
	Type Type
}

func testLocalTypeNameShadow() bool {
	x := IntOrString{Type: Type(7)}
	x.Type = Type(9)
	return x.Type == Type(9)
}

// a struct-typed field named as its type (Pair, function_ordering.go), whose
// Lean name is primed as the field's projection is
type pairEntry struct {
	Path []string
	Pair Pair
}

func testLocalStructTypeNameShadow() bool {
	e := pairEntry{Pair: Pair{x: 1, y: 2}}
	e.Pair = Pair{x: 3, y: e.Pair.y}
	p := &e.Pair
	p.y = 4
	return e.Pair.x == 3 && e.Pair.y == 4 && len(e.Path) == 0
}
