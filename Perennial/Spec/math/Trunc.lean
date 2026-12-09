/-
`math.Trunc`'s spec.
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

/-- `math.Trunc(x)` (`archTrunc(x)` on amd64): `x` rounded toward zero (`FloatValue.trunc`: `±⌊|x|⌋`,
the sign kept; `±∞` and NaN stay). -/
abbrev math.Trunc.spec : Prop :=
  ∀ (x : w64),
    {{ isPkgInit (PROP := IProp GF) pkg_id.math }}
      (App (Val (@! Trunc)) (Val #x))
    {{ (y : w64), RET #y; ⌜binary64.decode y = (binary64.decode x).trunc⌝ }}

end spec

end Perennial
