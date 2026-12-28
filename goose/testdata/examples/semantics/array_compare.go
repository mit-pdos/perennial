package semantics

type cmpIds [2]cmpId

func testArrayCompare() bool {
	a := [3]uint64{1, 2, 3}
	b := a
	return a == b && !(a != b) && a != [3]uint64{0, 2, 3} && a != [3]uint64{1, 2, 4}
}

func testArrayCompareElems() bool {
	x := uint64(5)
	return cmpIds{1, 2} == cmpIds{1, 2} && cmpIds{1, 2} != cmpIds{2, 1} &&
		[2]string{"a", "b"} == [2]string{"a", "b"} && [2]string{"a", "b"} != [2]string{"a", "c"} &&
		[1]*uint64{&x} == [1]*uint64{&x} &&
		[2]cmpPair{{1, 2}, {3, 4}} == [2]cmpPair{{1, 2}, {3, 4}} &&
		[2]cmpPair{{1, 2}, {3, 4}} != [2]cmpPair{{1, 2}, {3, 5}} &&
		[2][2]uint64{{1, 2}, {3, 4}} == [2][2]uint64{{1, 2}, {3, 4}} &&
		[2][2]uint64{{1, 2}, {3, 4}} != [2][2]uint64{{1, 2}, {4, 4}}
}

func testArrayCompareEmpty() bool {
	var a, b [0]uint64
	var c, d [0]any
	return a == b && !(a != b) && c == d
}

func testArrayCompareInterfaceElems() bool {
	return [2]any{uint64(1), "x"} == [2]any{uint64(1), "x"} &&
		[2]any{uint64(1), "x"} != [2]any{uint64(1), uint64(2)} &&
		[2]any{uint64(1), nil} != [2]any{uint64(1), "x"}
}

// the comparison stops at the first elements that differ: the cmpLists are not compared
func testArrayCompareStops() bool {
	a := [2]any{uint64(1), cmpList{n: 1}}
	b := [2]any{uint64(2), cmpList{n: 1}}
	return a != b
}

func testInterfaceCompareArray() bool {
	var a any = cmpArray{1, [2]cmpId{2, 3}}
	var b any = cmpArray{1, [2]cmpId{2, 3}}
	var c any = cmpArray{1, [2]cmpId{2, 4}}
	var d any = [2]uint64{1, 2}
	var e any = [2]uint64{1, 2}
	var f any = [3]uint64{1, 2, 3}
	return a == b && a != c && d == e && d != f
}

// arrayCompareUncomparableElem panics: the elements before the cmpLists are equal.
func arrayCompareUncomparableElem() bool {
	a := [2]any{uint64(1), cmpList{n: 1}}
	b := [2]any{uint64(1), cmpList{n: 2}}
	return a != b
}

// interfaceCompareUncomparableArray panics, although the arrays have no elements.
func interfaceCompareUncomparableArray() bool {
	var a any = [0]cmpList{}
	var b any = [0]cmpList{}
	return a == b
}
