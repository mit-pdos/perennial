/-
The proof of `unicode.lookupCaseRange`.
-/
module

public import Perennial.Spec.unicode.lookupCaseRange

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

theorem unicode.lookupCaseRange.wp_proof :
    unicode.lookupCaseRange.spec (GF := GF) (hG := hG) := fun r sl xs => by
  wp_start as ⟨#Hsl, %Hsorted⟩
  obtain ⟨Hne, Hpw⟩ := Hsorted
  ihave %Hlen := ownSlice_len _ _ _ $$ Hsl
  have hlenZ : sint.Z sl.len = xs.length := by
    obtain ⟨h1, h2⟩ := Hlen; simp only [sint.nat, sint.Z] at h1 h2 ⊢; omega
  wp_auto
  ihave HI : (∃ (lo hi : w64),
      "lo" ∷ lo_ptr ↦ lo ∗
      "hi" ∷ hi_ptr ↦ hi ∗
      "%Hb" ∷ ⌜0 ≤ sint.Z lo ∧ sint.Z lo ≤ sint.Z hi ∧ sint.Z hi ≤ xs.length⌝ ∗
      "%Hlo" ∷ ⌜∀ i (h : i < xs.length), i < sint.Z lo → sint.Z xs[i].Hi' < sint.Z r⌝ ∗
      "%Hhi" ∷ ⌜∀ i (h : i < xs.length), sint.Z hi ≤ i → sint.Z r < sint.Z xs[i].Lo'⌝ :
      IProp GF) $$ [lo hi]
  · iexists _, _
    iframe
    ipureintro
    refine ⟨⟨by word, by word, by omega⟩, fun i _ hi => absurd hi (by word), fun i h hi => by omega⟩
  wp_for HI
  wp_if_destruct
  · have Hm : sint.Z lo ≤ sint.Z ((lo + hi) >>> W64 1) ∧ sint.Z ((lo + hi) >>> W64 1) < sint.Z hi := by
      rw [unicode.shiftr_1_eq_div]; word
    generalize (lo + hi) >>> W64 1 = m at Hm ⊢
    have hm1 : sint.Z (m + W64 1) = sint.Z m + 1 := by word
    have hm : (sint.Z m).toNat < xs.length := by omega
    rw [ite_eq_left (by omega)]
    icases ownSlice_elem_acc (sint.Z m) xs[(sint.Z m).toNat] sl _ xs (by omega)
      (List.getElem?_eq_getElem hm) $$ Hsl with ⟨#Hcr, -⟩
    icases (unicode.CaseRange.CaseRange_access_load_Lo _ xs[(sint.Z m).toNat] DFrac.discard).access_strict
      $$ Hcr with ⟨#HLo, -⟩
    icases (unicode.CaseRange.CaseRange_access_load_Hi _ xs[(sint.Z m).toNat] DFrac.discard).access_strict
      $$ Hcr with ⟨#HHi, -⟩
    wp_auto
    have hmem := List.getElem_mem hm
    have hne := Hne _ hmem
    -- `rune(cr.Lo) <= r && r <= rune(cr.Hi)`
    wp_if_destruct
    · wp_if_destruct
      · -- `cr` contains `r`: the first one that does
        iapply wp_for_post_return
        wp_auto
        iapply HΦ
        iright
        iexists _
        iframe Hcr
        ipureintro
        rw [List.find?_eq_some_iff_getElem]
        refine ⟨by simp [unicode.inCaseRange, unicode.CaseRange.toT]; omega, (sint.Z m).toNat, hm, rfl, ?_⟩
        intro j hj
        have := List.pairwise_iff_getElem.1 Hpw j (sint.Z m).toNat (by omega) hm hj
        simp [unicode.inCaseRange, unicode.CaseRange.toT]
        omega
      · -- above `cr`
        wp_if_destruct
        · exfalso; omega
        wp_for_post
        iframe
        iexists (m + W64 1), hi
        iframe
        ipureintro
        refine ⟨⟨by omega, by omega, by omega⟩, fun i h hi' => ?_, Hhi⟩
        rcases (show i = (sint.Z m).toNat ∨ i < (sint.Z m).toNat by omega) with heq | hlt
        · simp only [heq]; omega
        · have := List.pairwise_iff_getElem.1 Hpw i (sint.Z m).toNat h hm hlt
          omega
    · -- below `cr`
      wp_if_destruct
      · wp_for_post
        iframe
        iexists lo, m
        iframe
        ipureintro
        refine ⟨⟨by omega, by omega, by omega⟩, Hlo, fun i h hi' => ?_⟩
        rcases (show i = (sint.Z m).toNat ∨ (sint.Z m).toNat < i by omega) with heq | hlt
        · simp only [heq]; omega
        · have := List.pairwise_iff_getElem.1 Hpw (sint.Z m).toNat i hm h hlt
          have := Hne _ (List.getElem_mem h)
          omega
      · exfalso; omega
  · -- loop exit: no range contains `r`
    have hc : ¬ sint.Z lo < sint.Z hi := Hif
    iapply HΦ
    ileft
    ipureintro
    refine ⟨rfl, ?_⟩
    rw [List.find?_eq_none]
    intro cr hcr
    obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hcr
    simp only [unicode.inCaseRange, unicode.CaseRange.toT]
    intro h1
    have ⟨h2, h3⟩ := of_decide_eq_true h1
    by_cases hlt : (i : Int) < sint.Z lo
    · have := Hlo i hi' hlt; omega
    · have := Hhi i hi' (by omega); omega

end proof

end Perennial
