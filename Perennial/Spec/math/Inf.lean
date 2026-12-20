/-
`math.Inf`'s spec.
-/
module

public import Perennial.Proof.math.Base

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : math.Assumptions]

/-- `math.Inf(sign)`: negative infinity for a negative sign, positive infinity otherwise. -/
abbrev math.Inf.spec : Prop :=
  ∀ (sign : w64),
    {{ isPkgInit (PROP := IProp GF) pkg_id.math }}
      (App (Val (@! Inf)) (Val #sign))
    {{ (y : w64), RET #y; ⌜y = if sint.Z sign < 0 then W64 0xfff0000000000000 else W64 0x7ff0000000000000⌝ }}

end spec

end Perennial
