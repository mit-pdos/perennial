/-
`math/big.Int.BitLen`'s spec.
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

/-- Bit length of the absolute value, with zero mapped to zero. -/
abbrev math.big.Int.BitLen.fracSpec (dq : DFrac) : Prop :=
  ∀ (p : Loc) (z : _root_.Int),
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ math.big.ownInt p z dq }}
      (App (Val (p @!! go.GoType.PointerType math.big.Int'.ty @!! go!"BitLen")) (Val #()))
    {{ (r : w64), RET #r; math.big.ownInt p z dq ∗
        ⌜sint.Z r = if z = 0 then 0 else (z.natAbs.log2 : _root_.Int) + 1⌝ }}

abbrev math.big.Int.BitLen.spec : Prop :=
  math.big.Int.BitLen.fracSpec (GF := GF) (hG := hG) (.own 1)

end spec

end Perennial
