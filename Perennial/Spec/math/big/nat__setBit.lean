/-
`math/big.nat.setBit`'s spec.
-/
module

public import Perennial.Proof.math.big.BitUpdate
public import Perennial.Proof.math.big.Operand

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

/-- Update bit i to b without changing any other bit, allowing in-place updates. -/
abbrev math.big.nat.setBit.spec : Prop :=
  ∀ (s x : GoSlice) (ws xs : List w64) (d : Option DFrac) (i b : w64),
    sameInput d s x ws xs → natNormalized xs → uint.Z b ≤ 1 →
    {{ (s ↦* ws ∗ ownSliceCap w64 s (DFrac.own 1) ∗ operand d x xs : IProp GF) }}
      (App (App (App (Val (s @!! nat.ty @!! go!"setBit")) (Val #x)) (Val #i)) (Val #b))
    {{ (r : GoSlice), RET #r; ∃ vs : List w64,
        r ↦* vs ∗ ownSliceCap w64 r (DFrac.own 1) ∗ operand d x xs ∗
        ⌜natNormalized vs ∧ writesBit (natValue xs) i.toNat (uint.Z b) (natValue vs)⌝ }}

end spec

end Perennial
