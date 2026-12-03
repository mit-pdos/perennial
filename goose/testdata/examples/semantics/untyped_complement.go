package semantics

// Unary `^` of an untyped integer constant is `-1 ^ x`, that is `-x - 1` (the Go spec: the
// mask of `^` is -1 for signed and untyped constants), at any size; `^` of a typed operand
// is unchanged.

func testUntypedComplement() bool {
	a := ^0
	b := ^4095
	c := ^-1
	d := ^(-4096)
	var e int64 = ^9223372036854775807
	var r rune = ^'a'
	return a == -1 && b == -4096 && c == 0 && d == 4095 && e == -9223372036854775808 && r == -98
}

// Beyond 64 bits: -(2^100)-1 rounds to -(2^100) at float64, and `^^x` is `x`.
func testUntypedComplementLarge() bool {
	var f float64 = ^(1 << 100)
	var g float64 = ^^(1 << 100)
	return f == -(1<<100) && g == 1<<100
}

// Rounding up to a page with a typed size: `^4095` converted to the size's type (a signed
// one: Go rejects -4096 at an unsigned type, where `&^ 4095` or `& ^uint64(4095)` is written).
func testUntypedComplementMask() bool {
	var size int = 5000
	var s64 int64 = 4096
	var z int = 0
	var u uint64 = 4097
	return (size+4095)&(^4095) == 8192 && (size+4095)&^4095 == 8192 &&
		(s64+4095)&(^4095) == 4096 && (z+4095)&(^4095) == 0 &&
		(u+4095)&(^uint64(4095)) == 8192 && (u+4095)&^4095 == 8192
}

// `^` of a typed operand is unchanged: all ones at an unsigned type, -x-1 at a signed one.
func testTypedComplement() bool {
	var b uint8 = 5
	var i int64 = 7
	var m int8 = -128
	return ^b == 250 && ^i == -8 && ^m == 127 && ^uint8(0) == 255
}
