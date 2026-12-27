/-
`wp_pures` on an array literal whose elements are composite literals (`[n]T{{...}, ...}`,
`arrayLitLitsPureWp?` in `Golang/Theory/ProofMode.lean`, `pure_wp_array_lit_lits` in
`Golang/Theory/ArrayLit.lean`): regression tests.

- `t_lits`: `[3][2]uint64{{1, 2}, {3, 4}, {5, 6}}` takes one step to the array value; the proof
  must use `pure_wp_array_lit_lits`, and the value must be the array of arrays.
- `t_partial`: `[3][2]uint64{{1, 2}}` gives only some elements: stepped as before (through the
  literal's `ArraySet` chain), to the same kind of value.
-/
module

public import Perennial.Golang.Theory

@[expose] public section

namespace Perennial
namespace ArrayLitLitsTest

open Iris Iris.BI

section
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- The element `{a, b}` of a `[n][2]uint64` literal. -/
abbrev pairLit (a b : w64) : keyed_element :=
  KeyedElement none (ElementLiteralValue [KeyedElement none (ElementExpression go.uint64 (Val #a)),
    KeyedElement none (ElementExpression go.uint64 (Val #b))])

theorem t_lits (Φ : val → IProp GF) :
    Φ #(array.mk 3 [array.mk (V := w64) 2 [W64 1, W64 2], array.mk 2 [W64 3, W64 4],
        array.mk 2 [W64 5, W64 6]]) ⊢
    WP (App (Val (GoInstruction (CompositeLiteral (go.ArrayType 3 (go.ArrayType 2 go.uint64)))))
      (LiteralValue [pairLit (W64 1) (W64 2), pairLit (W64 3) (W64 4), pairLit (W64 5) (W64 6)]))
      {{ Φ }} := by
  iintro HΦ
  wp_pures
  iexact HΦ

-- the literal took one step: the proof uses `pure_wp_array_lit_lits`
run_meta do
  let some v := (← Lean.withoutExporting (Lean.getConstInfo ``t_lits)).value? (allowOpaque := true) | throwError "no proof"
  unless v.getUsedConstants.contains ``pure_wp_array_lit_lits do
    throwError "t_lits: the array literal of literals was not taken in one step"

theorem t_partial (Φ : val → IProp GF) :
    (∀ v, Φ v) ⊢
    WP (App (Val (GoInstruction (CompositeLiteral (go.ArrayType 3 (go.ArrayType 2 go.uint64)))))
      (LiteralValue [pairLit (W64 1) (W64 2)])) {{ Φ }} := by
  iintro HΦ
  wp_pures
  iapply HΦ

run_meta do
  let some v := (← Lean.withoutExporting (Lean.getConstInfo ``t_partial)).value? (allowOpaque := true) | throwError "no proof"
  if v.getUsedConstants.contains ``pure_wp_array_lit_lits then
    throwError "t_partial: a partial literal was taken by pure_wp_array_lit_lits"

end

/-- info: 'Perennial.ArrayLitLitsTest.t_lits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms t_lits

end ArrayLitLitsTest
end Perennial
