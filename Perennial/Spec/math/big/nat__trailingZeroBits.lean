/-
`math/big.nat.trailingZeroBits`'s spec.
-/
module

public import Perennial.Proof.math.big.Base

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

/-- Count trailing zero bits of a normalized magnitude, returning zero for zero. -/
abbrev math.big.nat.trailingZeroBits.spec : Prop :=
  ∀ (s : GoSlice) (ws : List w64) (dq : DFrac), natNormalized ws →
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ s ↦*{dq} ws }}
      (App (Val (s @!! nat.ty @!! go!"trailingZeroBits")) (Val #()))
    {{ (r : w64), RET #r; s ↦*{dq} ws ∗
        ⌜uint.Z r = ((natValue ws).trailingZeros : _root_.Int)⌝ }}

end spec

end Perennial
