/-
`math.Frexp`'s spec.
-/
module

public import Perennial.Proof.math.Fraction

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

/-- Split finite normal inputs into a signed fraction in [0.5,1) in absolute value and an exponent. -/
abbrev math.Frexp.spec : Prop :=
  ∀ (f : w64),
    {{ isPkgInit (PROP := IProp GF) pkg_id.math }}
      (App (Val (@! Frexp)) (Val #f))
    {{ (fr e : w64), RET (PairV #fr #e); ⌜math.frexpResult f fr e⌝ }}

end spec

end Perennial
