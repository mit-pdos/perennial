// Package float holds Go evidence for the float rules of the Go semantics
// (Perennial/Golang/Defn/Predeclared.lean, Float64Semantics and Float32Semantics, over the IEEE
// 754 definitions of Perennial/Golang/Defn/Float.lean): unary minus (neg_float64, neg_float32),
// float-to-integer conversions (convert_float64_to_integer: no panic, truncation in range), and the sign facts proved in
// Perennial/Golang/Theory/Float.lean (lt_zero_false_of_sign_clear, *ToFloat64_sign_clear).
// Run: go test ./docs/design/float. The differential test of the definitions themselves is
// gen/ and check.lean (README.md).
package float

import (
	"math"
	"math/rand"
	"testing"
)

var sink int64

// neg_float64: -x runs on every float64 (no panic) and flips the sign bit, also of a zero, an
// infinity and a NaN; the model flips the sign bit of a non-NaN and gives an arbitrary NaN for a
// NaN (go.float64Results), which allows that.
func TestNeg(t *testing.T) {
	zero := 0.0 // a variable: -0.0 as a constant is +0
	cases := []float64{zero, math.Copysign(0, -1), 1.5, -2.25, math.Inf(1), math.Inf(-1), math.NaN(),
		math.SmallestNonzeroFloat64, math.MaxFloat64}
	for _, x := range cases {
		y := -x
		if math.Float64bits(y) != math.Float64bits(x)^(1<<63) {
			t.Errorf("-%v: bits %x, want %x", x, math.Float64bits(y), math.Float64bits(x)^(1<<63))
		}
	}
	if math.Float64bits(-zero) != 1<<63 {
		t.Errorf("-zero is not -0")
	}
	var f32 float32 = 3
	if -f32 != -3 {
		t.Errorf("float32 negation")
	}
}

// convert_float64_to_integer: int64(x) of a NaN, an infinity or an out-of-range float does
// not panic; its value is implementation-defined (Go spec, "Conversions between numeric
// types"), which the model's ArbitraryInt allows.
func TestFloatToIntNoPanic(t *testing.T) {
	for _, x := range []float64{math.NaN(), math.Inf(1), math.Inf(-1), 1e300, -1e300,
		math.Copysign(0, -1), 9.223372036854775807e18, -9.3e18} {
		sink += int64(x)
		sink += int64(uint64(x))
		sink += int64(int32(x))
		sink += int64(uint8(x))
	}
}

// convert_float64_to_integer, convert_float32_to_integer: T(x) of a finite x whose truncation
// toward zero fits T is that integer (the spec: "the fraction is discarded"), also for a negative
// fraction converted to an unsigned type, whose truncation 0 fits. The vectors of gen/ (f64toT,
// f32toT) check the rule on many more values.
func TestFloatToIntTruncates(t *testing.T) {
	negHalf, negOneish, big := -0.5, -0.999, math.Ldexp(1, 63)
	if uint(negHalf) != 0 || uint8(negOneish) != 0 || uint64(negHalf) != 0 || uint32(float32(negHalf)) != 0 {
		t.Errorf("negative fraction to unsigned")
	}
	if int64(-big) != math.MinInt64 || uint64(big) != 1<<63 || int64(math.Nextafter(big, 0)) != 1<<63-1024 {
		t.Errorf("2^63")
	}
	m128, p127, m25, p25 := -128.9, 127.9, -2.5, 2.5
	if int8(m128) != -128 || int8(p127) != 127 || int(m25) != -2 || int(p25) != 2 {
		t.Errorf("int8 bounds, truncation toward zero")
	}
	var f32, g32 float32 = -2.75, 65535.5
	if int32(f32) != -2 || uint16(g32) != 65535 {
		t.Errorf("float32")
	}
}

// lt_zero_false_of_sign_clear (a theorem): a float64 with a clear sign bit (+0, positive, +Inf, a NaN) is
// not < +0.
func TestSignClearNotBelowZero(t *testing.T) {
	special := []uint64{0, 1, 0x7FF0000000000000, 0x7FF0000000000001, 0x7FF8000000000000,
		0x7FFFFFFFFFFFFFFF, 0x3FF0000000000000, 0x000FFFFFFFFFFFFF}
	r := rand.New(rand.NewSource(1))
	for i := 0; i < 1000000; i++ {
		special = append(special, r.Uint64()&^(1<<63))
	}
	for _, b := range special {
		x := math.Float64frombits(b)
		if x < 0 {
			t.Fatalf("%x < 0", b)
		}
	}
	// the facts' premise matters: a set sign bit can be below +0 (-1), or not (-0, a NaN)
	if !(math.Float64frombits(0xBFF0000000000000) < 0) || math.Copysign(0, -1) < 0 || -math.NaN() < 0 {
		t.Fatalf("sign-set cases")
	}
}

// *ToFloat64_sign_clear (theorems): float64(n) of a non-negative integer has a clear sign bit (0 gives +0).
func TestIntToFloatSignClear(t *testing.T) {
	r := rand.New(rand.NewSource(2))
	us := []uint64{0, 1, math.MaxUint64, 1 << 63, 1<<53 + 1}
	for i := 0; i < 1000000; i++ {
		us = append(us, r.Uint64())
	}
	for _, u := range us {
		if math.Float64bits(float64(u))>>63 != 0 {
			t.Fatalf("float64(uint64 %d)", u)
		}
		if n := int64(u &^ (1 << 63)); math.Float64bits(float64(n))>>63 != 0 {
			t.Fatalf("float64(int64 %d)", n)
		}
		if math.Float64bits(float64(uint32(u)))>>63 != 0 {
			t.Fatalf("float64(uint32 %d)", uint32(u))
		}
		if n := int32(uint32(u) &^ (1 << 31)); math.Float64bits(float64(n))>>63 != 0 {
			t.Fatalf("float64(int32 %d)", n)
		}
	}
	if math.Float64bits(float64(int64(math.MaxInt64))) != 0x43E0000000000000 {
		t.Fatalf("float64(MaxInt64) rounds up to 2^63")
	}
}
