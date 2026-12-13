/-
`unicode.lookupCaseRange`'s spec.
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

/-- `lookupCaseRange(r, caseRange)`, a binary search of the sorted ranges `caseRange` (read-only):
a pointer to the range that contains `r`, or `nil` if none does. -/
abbrev unicode.lookupCaseRange.spec : Prop :=
  ∀ (r : w32) (sl : GoSlice) (xs : List unicode.CaseRange),
    {{ isPkgInit (PROP := IProp GF) pkg_id.unicode ∗ sl ↦*□ xs ∗
        ⌜unicode.caseRangesSorted xs⌝ }}
      (App (App (Val (@! lookupCaseRange)) (Val #r)) (Val #sl))
    {{ (p : Loc), RET #p;
        (⌜p = null ∧ xs.find? (fun cr => unicode.inCaseRange r cr.toT) = none⌝ ∨
          ∃ cr, ⌜xs.find? (fun cr => unicode.inCaseRange r cr.toT) = some cr⌝ ∗ p ↦□ cr) }}

end spec

end Perennial
