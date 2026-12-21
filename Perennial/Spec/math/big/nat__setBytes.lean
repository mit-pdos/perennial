/-
`math/big.nat.setBytes`'s spec.
-/
module

public import Perennial.Proof.math.big.Bytes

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

/-- Decode an unsigned big-endian byte string, including arbitrary leading zeros. -/
abbrev math.big.nat.setBytes.spec : Prop :=
  ∀ (s : GoSlice) (ws : List w64) (b : GoSlice) (bs : List w8) (dq : DFrac),
    {{ (s ↦* ws ∗ ownSliceCap w64 s (DFrac.own 1) ∗ b ↦*{dq} bs : IProp GF) }}
      (App (Val (s @!! nat.ty @!! go!"setBytes")) (Val #b))
    {{ (r : GoSlice), RET #r; ∃ vs : List w64, r ↦* vs ∗ ownSliceCap w64 r (DFrac.own 1) ∗
        b ↦*{dq} bs ∗ ⌜natNormalized vs ∧ natValue vs = byteValue bs⌝ }}

end spec

end Perennial
