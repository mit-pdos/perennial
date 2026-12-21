/-
`math/big.Int.TrailingZeroBits`'s spec.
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

/-- The number of trailing zero bits of the magnitude, with zero mapped to zero. -/
abbrev math.big.Int.TrailingZeroBits.fracSpec (dq : DFrac) : Prop :=
  ∀ (p : Loc) (z : _root_.Int),
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ math.big.ownInt p z dq }}
      (App (Val (p @!! go.GoType.PointerType math.big.Int'.ty @!! go!"TrailingZeroBits")) (Val #()))
    {{ (r : w64), RET #r; math.big.ownInt p z dq ∗ ⌜uint.Z r = (z.trailingZeros : _root_.Int)⌝ }}

abbrev math.big.Int.TrailingZeroBits.spec : Prop :=
  math.big.Int.TrailingZeroBits.fracSpec (GF := GF) (hG := hG) (.own 1)

end spec

end Perennial
