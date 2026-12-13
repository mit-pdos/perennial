/-
The proof of `unicode.SimpleFold`.
-/
module

public import Perennial.Spec.unicode.SimpleFold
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

theorem unicode.SimpleFold.wp_proof
    (wp_lookupCaseRange : unicode.lookupCaseRange.spec (GF := GF) (hG := hG))
    (wp_convertCase : unicode.convertCase.spec (GF := GF) (hG := hG)) :
    unicode.SimpleFold.spec (GF := GF) (hG := hG) := fun r => by
  wp_start as #Hpkg
  have hrW : W32 (sint.Z r) = r := by word
  ihave #Hinit := unicode.isInit_access $$ Hpkg
  icases Hinit with ⟨#HA, ⟨%slO, #HO, #HslO⟩, ⟨%slR, #HR, #HslR⟩, -⟩
  wp_auto
  wp_if_destruct
  · -- not a valid code point
    have h : unicode.simpleFoldOf r = r := by
      unfold unicode.simpleFoldOf; rw [ite_eq_left (by word)]
    rw [show (#r : val) = #(unicode.simpleFoldOf r) by rw [h]]
    iapply HΦ; itrivial
  wp_if_destruct
  · -- not a valid code point
    have h : unicode.simpleFoldOf r = r := by
      unfold unicode.simpleFoldOf; rw [ite_eq_left (by word)]
    rw [show (#r : val) = #(unicode.simpleFoldOf r) by rw [h]]
    iapply HΦ; itrivial
  wp_if_destruct
  · -- ASCII: `asciiFold`
    have hr0 : 0 ≤ sint.Z r := by word
    have hri : sint.Z (W64 (sint.Z r)) = sint.Z r := by word
    rw [ite_eq_left (by rw [hri]; word)]
    have hlt : (sint.Z (W64 (sint.Z r))).toNat < unicode.asciiFoldVal.arr.length := by
      rw [show unicode.asciiFoldVal.arr.length = 128 from rfl]; word
    icases array_acc (V := w16) _ (sint.Z (W64 (sint.Z r))) _ 128 unicode.asciiFoldVal
      (unicode.asciiFoldVal.arr[(sint.Z (W64 (sint.Z r))).toNat]) (by word)
      (List.getElem?_eq_getElem hlt) $$ HA with ⟨#He, -⟩
    have h : unicode.simpleFoldOf r =
        W32 (uint.Z unicode.asciiFoldVal.arr[(sint.Z (W64 (sint.Z r))).toNat]) := by
      have hidx : (sint.Z (W64 (sint.Z r))).toNat = sint.nat r := by rw [hri]; try rfl
      unfold unicode.simpleFoldOf
      rw [ite_eq_right (by word), ite_eq_left (by word)]
      try simp only [List.getD_eq_getElem?_getD]
      try simp only [← hidx, List.getElem?_eq_getElem hlt, Option.getD_some]
    generalize unicode.asciiFoldVal.arr[(sint.Z (W64 (sint.Z r))).toNat] = v at h ⊢
    wp_auto
    rw [h]; iapply HΦ; itrivial
  -- the binary search of `caseOrbit`
  have hr0 : 0 ≤ sint.Z r := by word
  have hr1 : 128 ≤ sint.Z r := by word
  have hr2 : sint.Z r ≤ 1114111 := by word
  ihave %HlenO := ownSlice_len _ _ _ $$ HslO
  have hlenO : sint.Z slO.len = 88 := by
    rw [unicode.caseOrbitVal_length'] at HlenO
    obtain ⟨h1, h2⟩ := HlenO; simp only [sint.nat, sint.Z] at h1 h2 ⊢; omega
  have hsortV : unicode.caseOrbitVal.Pairwise (fun a b => uint.Z a.From' < uint.Z b.From') :=
    List.pairwise_map.2 unicode.caseOrbitTab_sorted
  have hlenV := unicode.caseOrbitVal_length'
  ihave HI : (∃ (lo hi : w64),
      "lo" ∷ lo_ptr ↦ lo ∗
      "hi" ∷ hi_ptr ↦ hi ∗
      "%Hb" ∷ ⌜0 ≤ sint.Z lo ∧ sint.Z lo ≤ sint.Z hi ∧ sint.Z hi ≤ 88⌝ ∗
      "%Hlo" ∷ ⌜∀ i (h : i < unicode.caseOrbitVal.length), i < sint.Z lo →
        uint.Z unicode.caseOrbitVal[i].From' < sint.Z r⌝ ∗
      "%Hhi" ∷ ⌜∀ i (h : i < unicode.caseOrbitVal.length), sint.Z hi ≤ i →
        sint.Z r ≤ uint.Z unicode.caseOrbitVal[i].From'⌝ :
      IProp GF) $$ [lo hi]
  · iexists _, _
    iframe
    ipureintro
    refine ⟨⟨by word, by word, by word⟩, fun i _ hi => absurd hi (by word), fun i h hi => by word⟩
  wp_for HI
  wp_if_destruct
  · have hlt : sint.Z lo < sint.Z hi := by
      exact Hif
    have Hm : sint.Z lo ≤ sint.Z ((lo + hi) >>> W64 1) ∧ sint.Z ((lo + hi) >>> W64 1) < sint.Z hi := by
      rw [unicode.shiftr_1_eq_div]; word
    generalize (lo + hi) >>> W64 1 = m at Hm ⊢
    have hm1 : sint.Z (m + W64 1) = sint.Z m + 1 := by word
    have hm : (sint.Z m).toNat < unicode.caseOrbitVal.length := by omega
    try wp_auto
    rw [ite_eq_left (by omega)]
    icases ownSlice_elem_acc (sint.Z m) unicode.caseOrbitVal[(sint.Z m).toNat] slO _ _ (by omega)
      (List.getElem?_eq_getElem hm) $$ HslO with ⟨#Hp, -⟩
    icases (unicode.foldPair.foldPair_access_load_From _ unicode.caseOrbitVal[(sint.Z m).toNat]
      DFrac.discard).access_strict $$ Hp with ⟨#HF, -⟩
    wp_auto
    have hF : sint.Z (W32 (uint.Z unicode.caseOrbitVal[(sint.Z m).toNat].From')) =
        uint.Z unicode.caseOrbitVal[(sint.Z m).toNat].From' := by word
    wp_if_destruct
    · wp_for_post
      iframe
      iexists (m + W64 1), hi
      iframe
      ipureintro
      refine ⟨⟨by omega, by omega, by omega⟩, fun i h hi' => ?_, Hhi⟩
      rcases (show i = (sint.Z m).toNat ∨ i < (sint.Z m).toNat by omega) with heq | hlt
      · simp only [heq]; omega
      · have := List.pairwise_iff_getElem.1 hsortV i (sint.Z m).toNat h hm hlt
        omega
    · wp_for_post
      iframe
      iexists lo, m
      iframe
      ipureintro
      refine ⟨⟨by omega, by omega, by omega⟩, Hlo, fun i h hi' => ?_⟩
      rcases (show i = (sint.Z m).toNat ∨ (sint.Z m).toNat < i by omega) with heq | hlt
      · simp only [heq]; omega
      · have := List.pairwise_iff_getElem.1 hsortV (sint.Z m).toNat i hm h hlt
        omega
  · -- after the search: `lo` is the first entry not below `r`
    have hc : ¬ sint.Z lo < sint.Z hi := Hif
    have hlohi : sint.Z lo = sint.Z hi := by omega
    have htl := unicode.caseOrbitTab_length
    wp_if_destruct
    · have hlo : (sint.Z lo).toNat < unicode.caseOrbitVal.length := by omega
      rw [ite_eq_left (by omega)]
      icases ownSlice_elem_acc (sint.Z lo) unicode.caseOrbitVal[(sint.Z lo).toNat] slO _ _ (by omega)
        (List.getElem?_eq_getElem hlo) $$ HslO with ⟨#Hp, -⟩
      icases (unicode.foldPair.foldPair_access_load_From _ unicode.caseOrbitVal[(sint.Z lo).toNat]
        DFrac.discard).access_strict $$ Hp with ⟨#HF, -⟩
      icases (unicode.foldPair.foldPair_access_load_To _ unicode.caseOrbitVal[(sint.Z lo).toNat]
        DFrac.discard).access_strict $$ Hp with ⟨#HT, -⟩
      have hV := unicode.caseOrbitVal_getElem _ hlo
      have hw : ∀ x : w16, sint.Z (W32 (uint.Z x)) = uint.Z x := fun x => by word
      have hF : sint.Z (W32 (uint.Z unicode.caseOrbitVal[(sint.Z lo).toNat].From')) =
          uint.Z unicode.caseOrbitVal[(sint.Z lo).toNat].From' := by word
      wp_auto
      wp_if_destruct
      · -- `r` is in `caseOrbit`
        rw [ite_eq_left (by omega)]
        wp_auto
        have h : unicode.simpleFoldOf (W32 (uint.Z unicode.caseOrbitVal[(sint.Z lo).toNat].From')) =
            W32 (uint.Z unicode.caseOrbitVal[(sint.Z lo).toNat].To') := by
          have hsome : unicode.caseOrbitTab.find?
              (fun p => decide (uint.Z p.1 = sint.Z (W32 (uint.Z unicode.caseOrbitVal[(sint.Z lo).toNat].From')))) =
              some unicode.caseOrbitTab[(sint.Z lo).toNat] := by
            rw [List.find?_eq_some_iff_getElem]
            refine ⟨by rw [hV]; simp only [decide_eq_true_eq]; rw [hw]; rfl, (sint.Z lo).toNat, by omega, rfl,
              fun j hj => ?_⟩
            have hjV : j < unicode.caseOrbitVal.length := by omega
            have h2 := Hlo j hjV (by omega)
            rw [unicode.caseOrbitVal_getElem j hjV, hw] at h2
            simp only at h2
            simp only [Bool.not_eq_true', decide_eq_false_iff_not]
            rw [hw]; omega
          unfold unicode.simpleFoldOf
          rw [ite_eq_right (by omega), ite_eq_right (by omega), hsome, hV]
          rfl
        rw [← h]; iapply HΦ; itrivial
      · have hnone : unicode.caseOrbitTab.find? (fun p => decide (uint.Z p.1 = sint.Z r)) = none := by
          rw [List.find?_eq_none]
          intro p hp
          obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hp
          have hiV : i < unicode.caseOrbitVal.length := by omega
          have h3 := unicode.caseOrbitVal_getElem i hiV
          simp only [decide_eq_true_eq]
          intro heq
          rcases (show i < (sint.Z lo).toNat ∨ i = (sint.Z lo).toNat ∨ (sint.Z lo).toNat < i by omega)
            with h1 | h1 | h1
          · have h2 := Hlo i hiV (by omega); rw [h3] at h2; simp only at h2; omega
          · have e1 : unicode.caseOrbitVal[(sint.Z lo).toNat].From' = unicode.caseOrbitTab[i].1 := by
              rw [hV]; simp only [h1]
            apply Hif; rw [e1]
            exact (congrArg (fun z : Int => W32 z) heq).trans hrW
          · have h2 := List.pairwise_iff_getElem.1 hsortV _ i hlo hiV h1
            have h4 := Hhi _ hlo (by omega)
            rw [h3] at h2; simp only at h2; omega
        wp_apply wp_lookupCaseRange r slR unicode.caseRangesVal as %p Hp
        all_goals try (isplitl []; iexact HslR; ipureintro; exact unicode.caseRangesVal_sorted)
        all_goals try iexact HslR
        rw [unicode.caseRangesVal_find?] at *
        icases Hp with (⟨%hp, %hf⟩ | ⟨%cr, %hf, #Hcr⟩)
        · -- no range: `r` folds to itself
          subst hp
          have hf' : unicode.caseRangesTab.find? (unicode.inCaseRange r) = none := by
            simpa using hf
          try wp_auto
          have h : unicode.simpleFoldOf r = r := by
            unfold unicode.simpleFoldOf
            rw [ite_eq_right (by word), ite_eq_right (by word), hnone, hf']
          rw [show (#r : val) = #(unicode.simpleFoldOf r) by rw [h]]
          iapply HΦ; itrivial
        · obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hf
          ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hcr
          have hval : ∀ v : w32, unicode.simpleFoldOf r =
              (if unicode.convertCaseOf (W64 1) r t ≠ r then unicode.convertCaseOf (W64 1) r t
               else unicode.convertCaseOf (W64 0) r t) := by
            intro _
            unfold unicode.simpleFoldOf
            rw [ite_eq_right (by word), ite_eq_right (by word), hnone, ht]
          wp_if_destruct
          · exfalso; simp_all
          · wp_apply wp_convertCase (W64 1) r p (unicode.CaseRange.ofT t)
            all_goals try (isplitl []; iexact Hcr; ipureintro; word)
            rw [unicode.CaseRange.toT_ofT]
            wp_if_destruct
            · wp_apply wp_convertCase (W64 0) r p (unicode.CaseRange.ofT t)
              all_goals try (isplitl []; iexact Hcr; ipureintro; word)
              rw [unicode.CaseRange.toT_ofT, hval r, ite_eq_right (by simpa using Hif)]
              iapply HΦ; itrivial
            · rw [hval r, ite_eq_left (by simpa using Hif)]; iapply HΦ; itrivial
    · have hnone : unicode.caseOrbitTab.find? (fun p => decide (uint.Z p.1 = sint.Z r)) = none := by
        rw [List.find?_eq_none]
        intro p hp
        obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hp
        have hiV : i < unicode.caseOrbitVal.length := by omega
        have h3 := unicode.caseOrbitVal_getElem i hiV
        simp only [decide_eq_true_eq]
        intro heq
        have h2 := Hlo i hiV (by omega); rw [h3] at h2; simp only at h2; omega
      wp_apply wp_lookupCaseRange r slR unicode.caseRangesVal as %p Hp
      all_goals try (isplitl []; iexact HslR; ipureintro; exact unicode.caseRangesVal_sorted)
      all_goals try iexact HslR
      rw [unicode.caseRangesVal_find?] at *
      icases Hp with (⟨%hp, %hf⟩ | ⟨%cr, %hf, #Hcr⟩)
      · -- no range: `r` folds to itself
        subst hp
        have hf' : unicode.caseRangesTab.find? (unicode.inCaseRange r) = none := by
          simpa using hf
        try wp_auto
        have h : unicode.simpleFoldOf r = r := by
          unfold unicode.simpleFoldOf
          rw [ite_eq_right (by word), ite_eq_right (by word), hnone, hf']
        rw [show (#r : val) = #(unicode.simpleFoldOf r) by rw [h]]
        iapply HΦ; itrivial
      · obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hf
        ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hcr
        have hval : ∀ v : w32, unicode.simpleFoldOf r =
            (if unicode.convertCaseOf (W64 1) r t ≠ r then unicode.convertCaseOf (W64 1) r t
             else unicode.convertCaseOf (W64 0) r t) := by
          intro _
          unfold unicode.simpleFoldOf
          rw [ite_eq_right (by word), ite_eq_right (by word), hnone, ht]
        wp_if_destruct
        · exfalso; simp_all
        · wp_apply wp_convertCase (W64 1) r p (unicode.CaseRange.ofT t)
          all_goals try (isplitl []; iexact Hcr; ipureintro; word)
          rw [unicode.CaseRange.toT_ofT]
          wp_if_destruct
          · wp_apply wp_convertCase (W64 0) r p (unicode.CaseRange.ofT t)
            all_goals try (isplitl []; iexact Hcr; ipureintro; word)
            rw [unicode.CaseRange.toT_ofT, hval r, ite_eq_right (by simpa using Hif)]
            iapply HΦ; itrivial
          · rw [hval r, ite_eq_left (by simpa using Hif)]; iapply HΦ; itrivial

end proof

end Perennial
