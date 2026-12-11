package unittest

import "unsafe"

type myByteSlice []byte

func unsafeSliceData(s []int) *int {
	return unsafe.SliceData(s)
}

func unsafeSliceDataNamed(s myByteSlice) *byte {
	return unsafe.SliceData(s)
}

func unsafeSliceDataGeneric[S ~[]T, T any](s S) *T {
	return unsafe.SliceData(s)
}

func unsafeString(p *byte, n int) string {
	return unsafe.String(p, n)
}

func unsafeStringUint8(p *byte, n uint8) string {
	return unsafe.String(p, n)
}

func unsafeStringNil() string {
	return unsafe.String(nil, 0)
}

func unsafeStringData(s string) *byte {
	return unsafe.StringData(s)
}
