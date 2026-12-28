/-
The proof of `unicode.to`.
-/
module

public import Perennial.Spec.unicode.to
public import Perennial.Spec.unicode.lookupCaseRange
public import Perennial.Spec.unicode.convertCase

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : unicode.Assumptions]

theorem unicode.to.wp_proof
    (wp_lookupCaseRange : unicode.lookupCaseRange.spec (GF := GF) (hG := hG))
    (wp_convertCase : unicode.convertCase.spec (GF := GF) (hG := hG)) :
    unicode.to.spec (GF := GF) (hG := hG) := by
  intro c r sl
  wp_start as ⟨#Hsl, %Hc⟩
  wp_auto
  wp_if_destruct
  · exfalso; word
  wp_if_destruct
  · exfalso; word
  wp_apply wp_lookupCaseRange r sl unicode.caseRangesVal as %p Hp
  · iframe Hsl; ipureintro; exact unicode.caseRangesVal_sorted
  rw [unicode.caseRangesVal_find?] at *
  icases Hp with (⟨%hp, %hf⟩ | ⟨%cr, %hf, #Hcr⟩)
  · subst hp
    have hf' : unicode.caseRangesTab.find? (unicode.inCaseRange r) = none := by simpa using hf
    wp_auto
    have h : unicode.toCase c r = r := by unfold unicode.toCase; rw [hf']
    rw [h, hf', Option.isSome_none]
    iapply HΦ; itrivial
  · obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hf
    ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hcr
    wp_if_destruct
    · exact absurd rfl Hnn
    wp_apply wp_convertCase c r p (unicode.CaseRange.ofT t)
    · iframe Hcr; ipureintro; exact Hc
    rw [unicode.CaseRange.toT_ofT]
    have h : unicode.toCase c r = unicode.convertCaseOf c r t := by unfold unicode.toCase; rw [ht]
    rw [h, ht, Option.isSome_some]
    iapply HΦ; itrivial

end proof

end Perennial
