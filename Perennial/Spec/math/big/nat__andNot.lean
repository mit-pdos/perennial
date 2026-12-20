/-
`math/big.nat.andNot`'s spec.
-/
module

public import Perennial.Proof.math.big.Bitwise
public import Perennial.Proof.math.big.Resize

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : math.big.Assumptions]

/-- Compute andNot on magnitudes, retaining any separate inputs and the old backing array. -/
abbrev math.big.nat.andNot.spec : Prop :=
  ∀ (s x y : GoSlice) (ws xs ys : List w64) (dx dy : Option DFrac),
    sameInput dx s x ws xs → sameInput dy s y ws ys →
    {{ (s ↦* ws ∗ ownSliceCap w64 s (DFrac.own 1) ∗ operand dx x xs ∗ operand dy y ys : IProp GF) }}
      (App (App (Val (s @!! nat.ty @!! go!"andNot")) (Val #x)) (Val #y))
    {{ (r : GoSlice), RET #r; ∃ vs : List w64,
        r ↦* vs ∗ ownSliceCap w64 r (DFrac.own 1) ∗ operand dx x xs ∗ operand dy y ys ∗
        oldStorage s r ws ∗
        ⌜natNormalized vs ∧ bitwise (fun a b => a && !b) (natValue xs) (natValue ys) (natValue vs)⌝ }}

end spec

end Perennial
