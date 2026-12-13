/-
The builtin `min` and `max` on integers (regression test for `Perennial/Golang/Theory/MinMax.lean`).

`max(x, y)` at `uint64`, `min(x, y)` at `int` (signed: `min(-1, 1)` is `-1`), at `byte` (an alias
of `uint8`) and at a type whose underlying type is `int64` (a named type such as
`time.Duration`), each applied with `wp_apply` inside a `let:`.
-/
module

public import Perennial.Golang.Theory.MinMax

@[expose] public section

namespace Perennial
namespace MinMaxTest

open Iris Iris.BI Iris.ProofMode

section
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [GoSemanticsFunctions] [go.PreSemantics]

/-- `max(x, y)` at `uint64` is at least both. -/
theorem max_uint64_ge (x y : w64) (Φ : val → IProp GF) :
    (∀ m : w64, ⌜uint.Z x ≤ uint.Z m ∧ uint.Z y ≤ uint.Z m⌝ -∗ Φ #m) ⊢
      WP gl(let: "m" := (App (App (Val #(functions go.max [go.uint64, go.uint64])) (Val #x))
        (Val #y)) in "m") {{ Φ }} := by
  iintro H
  wp_apply wp_max_uint64 x y
  iapply H
  ipureintro
  split <;> omega

/-- `min(-1, 1)` at `int` is `-1`: the comparison is signed. -/
theorem min_int_signed (Φ : val → IProp GF) :
    Φ #(W64 (-1)) ⊢
      WP gl(let: "m" := (App (App (Val #(functions go.min [go.int, go.int])) (Val #(W64 (-1))))
        (Val #(W64 1))) in "m") {{ Φ }} := by
  iintro H
  wp_apply wp_min_int (W64 (-1)) (W64 1)
  split
  · iexact H
  · rename_i h; exact absurd (by decide) h

/-- `min(x, y)` at `byte`. -/
theorem min_byte_le (x y : w8) (Φ : val → IProp GF) :
    (∀ m : w8, ⌜uint.Z m ≤ uint.Z x ∧ uint.Z m ≤ uint.Z y⌝ -∗ Φ #m) ⊢
      WP gl(let: "m" := (App (App (Val #(functions go.min [go.byte, go.byte])) (Val #x))
        (Val #y)) in "m") {{ Φ }} := by
  iintro H
  wp_apply wp_min_uint8 x y
  iapply H
  ipureintro
  split <;> omega

/-- `max(x, y)` at a type whose underlying type is `int64`. -/
theorem max_named_int64 {t : go.GoType} [t ↓u go.int64] (x y : w64) (Φ : val → IProp GF) :
    (∀ m : w64, ⌜sint.Z x ≤ sint.Z m ∧ sint.Z y ≤ sint.Z m⌝ -∗ Φ #m) ⊢
      WP gl(let: "m" := (App (App (Val #(functions go.max [t, t])) (Val #x)) (Val #y)) in "m")
        {{ Φ }} := by
  iintro H
  wp_apply wp_max_int64 x y
  iapply H
  ipureintro
  split <;> omega

end

/--
info: 'Perennial.MinMaxTest.max_named_int64' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms max_named_int64

end MinMaxTest
end Perennial
