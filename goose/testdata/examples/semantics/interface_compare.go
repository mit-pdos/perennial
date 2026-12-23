package semantics

import "unsafe"

type cmpId uint64

type cmpPair struct{ a, b uint64 }

type cmpNested struct {
	id   cmpId
	pair cmpPair
	name string
	p    *uint64
	v    any
}

type cmpArray struct {
	n   uint64
	ids [2]cmpId
}

type cmpUnsafe struct {
	n uint64
	p unsafe.Pointer
}

// cmpList is not comparable: comparing two interfaces that hold it panics, even
// when an earlier field differs.
type cmpList struct {
	n    uint64
	list []uint64
}

func testInterfaceCompareStruct() bool {
	var a any = cmpPair{1, 2}
	var b any = cmpPair{1, 2}
	var c any = cmpPair{1, 3}
	var d any = struct{ a, b uint64 }{1, 2}
	var e any = struct{ a, b uint64 }{1, 2}
	return a == b && a != c && a != d && d == e
}

func testInterfaceCompareNested() bool {
	x := uint64(5)
	var a any = cmpNested{1, cmpPair{2, 3}, "x", &x, cmpId(4)}
	var b any = cmpNested{1, cmpPair{2, 3}, "x", &x, cmpId(4)}
	var c any = cmpNested{1, cmpPair{2, 4}, "x", &x, cmpId(4)}
	return a == b && a != c
}

// The model has no rule for == of arrays, so n differs.
func testInterfaceCompareArrayField() bool {
	var a any = cmpArray{n: 1}
	var b any = cmpArray{n: 2}
	return a != b
}

func testInterfaceCompareUnsafePointer() bool {
	x := uint64(5)
	p := unsafe.Pointer(&x)
	var a any = p
	var b any = p
	var c any = cmpUnsafe{1, p}
	var d any = cmpUnsafe{1, p}
	return a == b && c == d
}

func testInterfaceCompareUncomparableOtherType() bool {
	var a any = cmpList{n: 1}
	var b any = cmpPair{1, 2}
	return a != b && a != nil
}

// interfaceCompareUncomparable panics.
func interfaceCompareUncomparable() bool {
	var a any = cmpList{n: 1}
	var b any = cmpList{n: 2}
	return a != b
}
