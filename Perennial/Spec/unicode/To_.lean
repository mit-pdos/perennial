/-
`unicode.To`'s spec.
-/
module

public import Perennial.Proof.unicode.CaseDefs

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

/-- `To(_case, r)` for a case `_case` (`UpperCase`, `LowerCase` or `TitleCase`): `r` in that case (`toCase`). -/
abbrev unicode.To.spec : Prop :=
  ∀ (c : w64) (r : w32),
    {{ isPkgInit (PROP := IProp GF) pkg_id.unicode ∗ ⌜0 ≤ sint.Z c ∧ sint.Z c < 3⌝ }}
      (App (App (Val (@! To)) (Val #c)) (Val #r))
    {{ RET #(unicode.toCase c r); True }}

end spec

end Perennial
