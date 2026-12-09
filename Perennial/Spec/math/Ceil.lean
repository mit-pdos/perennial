/-
`math.Ceil`'s spec.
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

/-- `math.Ceil(x)` (`archCeil(x)` on amd64): `x` rounded toward `+∞` (`FloatValue.ceil`: `⌈x⌉`, the
sign kept, `Ceil(-0.5) = -0`; `±∞` and NaN stay). For a finite `x` of value `q`, the result's value
is `⌈q⌉` (`signed_ceil`). -/
abbrev math.Ceil.spec : Prop :=
  ∀ (x : w64),
    {{ isPkgInit (PROP := IProp GF) pkg_id.math }}
      (App (Val (@! Ceil)) (Val #x))
    {{ (y : w64), RET #y; ⌜binary64.decode y = (binary64.decode x).ceil⌝ }}

end spec

end Perennial
