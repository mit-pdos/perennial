/-
`math.archLog`'s spec.
-/
module

public import Perennial.Proof.math.PortableLog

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

/-- `math.archLog(x)` returns the exact bits of the portable algorithm on `logDomain`. -/
abbrev math.archLog.spec : Prop :=
  ∀ (x : w64),
    {{ isPkgInit (PROP := IProp GF) pkg_id.math }}
      (App (Val (@! archLog)) (Val #x))
    {{ (y : w64), RET #y; ⌜math.logDomain x → y = math.portableLog x⌝ }}

end spec

end Perennial
