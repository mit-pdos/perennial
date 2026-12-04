package semantics

import (
	"go/constant"
	"go/token"
	"go/types"
	"math/big"
	"testing"
)

// Go evidence for the semantics' `complement_untyped_int` rule
// (Golang/Defn/Predeclared.lean): `^x` of an untyped integer constant `x` is `-x - 1`, at any
// size. Go's type checker (go/types, which shares its constant arithmetic with the compiler)
// evaluates `^(x)` for each `x`, and the result is compared with the rule's.
func TestUntypedComplementConst(t *testing.T) {
	xs := []string{"0", "1", "-1", "4095", "-4096", "4096", "'a'",
		"9223372036854775807", "-9223372036854775808", "18446744073709551615", "18446744073709551616",
		"1 << 100", "-(1 << 100)", "1<<200 - 1", "-(1<<500 + 12345)"}
	for _, x := range xs {
		tv, err := types.Eval(token.NewFileSet(), nil, token.NoPos, "^("+x+")")
		if err != nil {
			t.Fatalf("^(%s): %v", x, err)
		}
		xv, err := types.Eval(token.NewFileSet(), nil, token.NoPos, x)
		if err != nil {
			t.Fatalf("%s: %v", x, err)
		}
		v, ok := new(big.Int).SetString(xv.Value.ExactString(), 10)
		if !ok {
			t.Fatalf("%s: not an integer constant", x)
		}
		want := new(big.Int).Sub(new(big.Int).Neg(v), big.NewInt(1))
		if b := tv.Type.(*types.Basic); b.Info()&types.IsUntyped == 0 {
			t.Fatalf("^(%s) has type %v, not untyped", x, tv.Type)
		}
		if got := tv.Value.ExactString(); got != want.String() {
			t.Fatalf("^(%s) = %s, the rule gives %s", x, got, want)
		}
		if tv.Value.Kind() != constant.Int {
			t.Fatalf("^(%s) is not an integer", x)
		}
	}
}

// The same as the compiler folds them: constant expressions, exact at any size.
func TestUntypedComplementCompiled(t *testing.T) {
	const big = 1 << 100
	const nbig = ^big
	if nbig != -big-1 || nbig+big != -1 || ^^big != big {
		t.Fatal("^ of a large untyped constant")
	}
	a, b, c, d := ^0, ^4095, ^-1, ^(-4096)
	if a != -1 || b != -4096 || c != 0 || d != 4095 {
		t.Fatal("^ of a small untyped constant")
	}
	var f float64 = ^(1 << 100)
	if f != -(1 << 100) {
		t.Fatal("^(1<<100) at float64")
	}
}

// `(size + 4095) & ^4095` with a typed size rounds up to a multiple of 4096, at signed and
// unsigned types; `^` of a typed operand is unchanged (all ones at an unsigned type, -x-1 at
// a signed one).
func TestComplementMaskAndTyped(t *testing.T) {
	for _, size := range []int{0, 1, 4095, 4096, 4097, 1 << 20} {
		if got, want := (size+4095)&^4095, (size+4095)/4096*4096; got != want {
			t.Fatalf("int %d: %d, want %d", size, got, want)
		}
		u := uint64(size)
		if got, want := (u+4095)&^4095, (u+4095)/4096*4096; got != want {
			t.Fatalf("uint64 %d: %d, want %d", u, got, want)
		}
	}
	for x := 0; x < 256; x++ {
		if ^uint8(x) != uint8(255-x) {
			t.Fatalf("uint8 %d", x)
		}
		if ^int8(x-128) != int8(-(x-128)-1) {
			t.Fatalf("int8 %d", x-128)
		}
	}
	for _, x := range []int64{0, 1, -1, 7, -9223372036854775808, 9223372036854775807} {
		if ^x != -x-1 {
			t.Fatalf("int64 %d", x)
		}
	}
	for _, x := range []uint64{0, 1, 4095, 18446744073709551615} {
		if ^x != 18446744073709551615-x {
			t.Fatalf("uint64 %d", x)
		}
	}
}
