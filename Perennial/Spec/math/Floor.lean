/-
`math.Floor`'s spec.
-/
module

public import Perennial.Proof.math.Base
public import Perennial.Golang.Theory.FloatInt

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std ieee754

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : math.Assumptions]

/-- `math.Floor(x)` (`archFloor(x)` on amd64): `x` rounded toward `-∞` (`FloatValue.floor`: `⌊x⌋`, the
sign kept, `Floor(-0) = -0`; `±∞` and NaN stay). For a finite `x` of value `q`, the result's value is
`⌊q⌋` (`signed_floor`). -/
abbrev math.Floor.spec : Prop :=
  ∀ (x : w64),
    {{ isPkgInit (PROP := IProp GF) pkg_id.math }}
      (App (Val (@! Floor)) (Val #x))
    {{ (y : w64), RET #y; ⌜binary64.decode y = (binary64.decode x).floor⌝ }}

end spec

end Perennial
