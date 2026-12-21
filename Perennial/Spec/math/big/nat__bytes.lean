/-
`math/big.nat.bytes`'s spec.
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

/-- Write the magnitude into a zeroed buffer and return the start of its shortest encoding. -/
abbrev math.big.nat.bytes.spec : Prop :=
  ∀ (s : GoSlice) (ws : List w64) (dq : DFrac) (b : GoSlice) (n : Nat),
    natValue ws < 256 ^ n →
    {{ (s ↦*{dq} ws ∗ b ↦* List.replicate n (W8 0) : IProp GF) }}
      (App (Val (s @!! nat.ty @!! go!"bytes")) (Val #b))
    {{ (i : w64), RET #i; ∃ bs : List w8, s ↦*{dq} ws ∗ b ↦* bs ∗
        ⌜bs.length = n ∧ byteValue bs = natValue ws ∧
          0 ≤ sint.Z i ∧ sint.Z i ≤ sint.Z b.len ∧
          (∀ j, j < sint.nat i → bs[j]? = some (W8 0)) ∧ bs[sint.nat i]? ≠ some (W8 0)⌝ }}

end spec

end Perennial
