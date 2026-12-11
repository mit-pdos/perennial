package semantics

import "unsafe"

type unsafeNamedBytes []byte

func unsafeGenericSliceData[S ~[]T, T any](s S) *T {
	return unsafe.SliceData(s)
}

func testUnsafeSliceData() bool {
	var nilSlice []byte
	subNil := nilSlice[0:0]
	empty := make([]byte, 0)
	backing := make([]byte, 4)
	backing[2] = 42
	sub := backing[2:2]
	named := unsafeNamedBytes{7, 8}
	return unsafe.SliceData(nilSlice) == nil &&
		unsafe.SliceData(subNil) == nil &&
		unsafe.SliceData(empty) != nil &&
		unsafe.SliceData(sub) == &backing[2] &&
		*unsafe.SliceData(sub) == 42 &&
		unsafe.SliceData(named) == &named[0] &&
		*unsafeGenericSliceData(named) == 7
}

func testUnsafeString() bool {
	b := []byte{65, 66, 67}
	s := unsafe.String(&b[0], len(b))
	b2 := []byte{88, 89, 90}
	var n uint8 = 2
	s2 := unsafe.String(&b2[0], n)
	return s == "ABC" && s2 == "XY" && unsafe.String(nil, 0) == ""
}
