/-
`math.ceil`'s spec.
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

/-- `math.ceil(x)` (`-Floor(-x)`): `x` rounded toward `+∞` (`FloatValue.ceil`). -/
abbrev math.ceil.spec : Prop :=
  ∀ (x : w64),
    {{ isPkgInit (PROP := IProp GF) pkg_id.math }}
      (App (Val (@! ceil)) (Val #x))
    {{ (y : w64), RET #y; ⌜binary64.decode y = (binary64.decode x).ceil⌝ }}

end spec

end Perennial
