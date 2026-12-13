/-
`unicode.convertCase`'s spec.
-/
module

public import Perennial.Proof.unicode.Base

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : unicode.Assumptions]

/-- `convertCase(_case, r, cr)` for a case `_case` (`UpperCase`, `LowerCase` or `TitleCase`, an
index of `cr.Delta`) and a range `cr` (read-only): `convertCaseOf`. -/
abbrev unicode.convertCase.spec : Prop :=
  ∀ (c : w64) (r : w32) (p : Loc) (cr : unicode.CaseRange),
    {{ isPkgInit (PROP := IProp GF) pkg_id.unicode ∗ p ↦□ cr ∗
        ⌜0 ≤ sint.Z c ∧ sint.Z c < 3⌝ }}
      (App (App (App (Val (@! convertCase)) (Val #c)) (Val #r)) (Val #p))
    {{ RET #(unicode.convertCaseOf c r cr.toT); True }}

end spec

end Perennial
