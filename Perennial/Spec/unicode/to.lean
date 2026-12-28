/-
`unicode.to`'s spec.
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

/-- `to(_case, r, caseRange)` for a case `_case` (`UpperCase`, `LowerCase` or `TitleCase`) over the ranges of Go's table
`CaseRanges` (read-only): `r` in that case (`toCase`), and whether a range contains it. -/
abbrev unicode.to.spec : Prop :=
  ∀ (c : w64) (r : w32) (sl : GoSlice),
    {{ isPkgInit (PROP := IProp GF) pkg_id.unicode ∗ sl ↦*□ unicode.caseRangesVal ∗ ⌜0 ≤ sint.Z c ∧ sint.Z c < 3⌝ }}
      (App (App (App (Val (@! to)) (Val #c)) (Val #r)) (Val #sl))
    {{ RET (PairV #(unicode.toCase c r) #((unicode.caseRangesTab.find? (unicode.inCaseRange r)).isSome)); True }}

end spec

end Perennial
