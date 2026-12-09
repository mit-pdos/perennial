package semantics

// A generic type whose type parameters are named like names goose renames
// (Val, Index), next to a plain one (T).

type renamedParams[Val any, T any, Index any] struct {
	v Val
	t T
	i Index
}

func (r renamedParams[Val, T, Index]) getV() Val {
	return r.v
}

func (r *renamedParams[Val, T, Index]) setI(i Index) {
	r.i = i
}

func testGenericRenamedParams() bool {
	r := renamedParams[uint64, bool, uint32]{v: 3, t: true, i: 5}
	r.setI(6)
	return r.getV() == 3 && r.t && r.i == 6
}

// Instantiations that differ only in the order of their arguments are
// different types.
func testGenericRenamedParamsDistinct() bool {
	var x any = renamedParams[uint64, bool, uint64]{}
	_, ok1 := x.(renamedParams[uint64, bool, uint64])
	_, ok2 := x.(renamedParams[bool, uint64, uint64])
	_, ok3 := x.(renamedParams[uint64, uint64, bool])
	return ok1 && !ok2 && !ok3
}
