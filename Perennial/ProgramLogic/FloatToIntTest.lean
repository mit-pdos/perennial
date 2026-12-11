/-
Float-to-integer conversions (regression test and semantics witness).

`T(x)` of a `float64` or `float32` `x` to an integer type `T` (`go.convert_float64_to_integer`,
`go.convert_float32_to_integer`) is the truncation of `x` toward zero when `T` represents it, and
any value of `T` for NaN, `±∞` and a truncation out of `T`'s range (the Go spec leaves those to
the implementation). The evidence against Go is `docs/design/float/` (`f2i` vectors). This file
checks, on the semantics itself:

* the rule's truncation and bounds on concrete values (`float64Trunc`, `go.integerBounds`): `-0.5`
  truncates to `0`, which fits `uint` (`uint(-0.5)` is `0`), and `2 ^ 63` fits `uint64`, not
  `int64`;
* in range, `int64(x)` returns the truncation (`int64_of_inrange`), through
  `wp_float64_to_integer_inrange` before `wp_auto` and `float64_to_integer_expr_of_fits` after it;
* for any `x`, `int64(x)`, `int(x)` and `uint64(x)` return (`int64_any`, `int_any`, `uint64_any`):
  out of range the model does not get stuck.
-/
module

public import Perennial.Golang.Theory.FloatRound

@[expose] public section

namespace Perennial
namespace FloatToIntTest

open Iris Iris.BI ieee754

/-- `-0.5` (`0xBFE0000000000000`) truncates to `0`. -/
example : float64Trunc (BitVec.ofNat 64 0xBFE0000000000000) = some 0 := by decide +kernel
/-- `-1.5` truncates to `-1`. -/
example : float64Trunc (BitVec.ofNat 64 0xBFF8000000000000) = some (-1) := by decide +kernel
/-- `2 ^ 63` (`0x43E0000000000000`) truncates to `2 ^ 63`. -/
example : float64Trunc (BitVec.ofNat 64 0x43E0000000000000) = some (2 ^ 63) := by decide +kernel
/-- NaN and `+∞` have no truncation. -/
example : float64Trunc (BitVec.ofNat 64 0x7FF8000000000000) = none := by decide +kernel
example : float64Trunc (BitVec.ofNat 64 0x7FF0000000000000) = none := by decide +kernel
/-- `float32` `-2.75` (`0xC0300000`) truncates to `-2`. -/
example : float32Trunc (BitVec.ofNat 32 0xC0300000) = some (-2) := by decide +kernel

example : (go.integerBounds go.uint).1 ≤ 0 := by rw [go.integerBounds_uint]; decide
example : ¬ (2 ^ 63 ≤ (go.integerBounds go.int64).2) := by rw [go.integerBounds_int64]; decide
example : 2 ^ 63 ≤ (go.integerBounds go.uint64).2 := by rw [go.integerBounds_uint64]; decide

section
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [GoSemanticsFunctions] [go.PreSemantics]

/-- `int64(x)` of a `float64` whose truncation `n` fits `int64` is `n`. -/
theorem int64_of_inrange (v : w64) (n : Int) (hn : float64Trunc v = some n) (h1 : -2 ^ 63 ≤ n)
    (h2 : n < 2 ^ 63) (Φ : val → IProp GF) :
    Φ #(W64 n) ⊢ WP (App (Val (GoInstruction (Convert go.float64 go.int64))) (Val #v)) {{ Φ }} := by
  iintro H
  wp_auto
  rw [float64_to_integer_expr_of_fits hn (by rw [go.integerBounds_int64]; exact h1)
    (by rw [go.integerBounds_int64]; simp only; omega)]
  wp_auto
  iexact H

/-- The same, stepping with `wp_float64_to_integer_inrange` before `wp_auto`. -/
example (v : w64) (n : Int) (hn : float64Trunc v = some n) (h1 : -2 ^ 63 ≤ n) (h2 : n < 2 ^ 63)
    (Φ : val → IProp GF) :
    Φ #(W64 n) ⊢ WP (App (Val (GoInstruction (Convert go.float64 go.int64))) (Val #v)) {{ Φ }} := by
  iintro H
  iapply wp_float64_to_integer_inrange go.int64 hn (by rw [go.integerBounds_int64]; exact h1)
    (by rw [go.integerBounds_int64]; simp only; omega)
  wp_auto
  iexact H

/-- `int64(x)` of any `float64` returns. -/
theorem int64_any (v : w64) (Φ : val → IProp GF) :
    (∀ x : w64, Φ #x) ⊢
      WP gl(let: "x" := (App (Val (GoInstruction (Convert go.float64 go.int64))) (Val #v)) in "x")
        {{ Φ }} := by
  iintro H
  wp_auto
  wp_apply wp_float64_to_int64 as %x Hx
  iapply H

/-- `int(x)` of any `float64` returns, the truncation when it fits. -/
theorem int_any (v : w64) (Φ : val → IProp GF) :
    (∀ x : w64, ⌜∀ n, float64Trunc v = some n → -2 ^ 63 ≤ n → n < 2 ^ 63 → x = W64 n⌝ -∗ Φ #x) ⊢
      WP gl(let: "x" := (App (Val (GoInstruction (Convert go.float64 go.int))) (Val #v)) in "x")
        {{ Φ }} := by
  iintro H
  wp_auto
  wp_apply wp_float64_to_int as %x %Hx
  iapply H $$ %x %Hx

/-- `uint64(x)` of any `float64` returns, the truncation when it fits. -/
theorem uint64_any (v : w64) (Φ : val → IProp GF) :
    (∀ x : w64, ⌜∀ n, float64Trunc v = some n → 0 ≤ n → n < 2 ^ 64 → x = W64 n⌝ -∗ Φ #x) ⊢
      WP gl(let: "x" := (App (Val (GoInstruction (Convert go.float64 go.uint64))) (Val #v)) in "x")
        {{ Φ }} := by
  iintro H
  wp_auto
  wp_apply wp_float64_to_uint64 as %x %Hx
  iapply H $$ %x %Hx

end

/--
info: 'Perennial.FloatToIntTest.uint64_any' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms uint64_any

end FloatToIntTest
end Perennial
