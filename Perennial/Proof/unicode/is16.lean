/-
The proof of `unicode.is16`.
-/
module

public import Perennial.Spec.unicode.is16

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

theorem unicode.is16.wp_proof : unicode.is16.spec (GF := GF) (hG := hG) := fun sl rs r => by
  wp_start as ⟨#Hsl, %Hpre⟩
  obtain ⟨Hlin, Hst⟩ := Hpre
  ihave %Hlen := ownSlice_len _ _ _ $$ Hsl
  have hlenZ : sint.Z sl.len = rs.length := by
    obtain ⟨h1, h2⟩ := Hlen; simp only [sint.nat, sint.Z] at h1 h2 ⊢; omega
  wp_auto
  wp_if_destruct
  · -- the linear search
    rename_i k_ptr
    irename : (k_ptr ↦ zero_val w64 : IProp GF) => k
    ihave IH : iprop(∃ (n kv : w64),
        "i" ∷ i_ptr ↦ n ∗
        "k" ∷ k_ptr ↦ kv ∗
        "%Hn" ∷ ⌜0 ≤ sint.Z n ∧ sint.Z n ≤ rs.length ∧
          unicode.lin16 (rs.drop (sint.nat n)) r = unicode.lin16 rs r⌝) $$ [i k]
    · iexists _, _
      iframe
      ipureintro
      refine ⟨by word, by word, by rw [show sint.nat (W64 0) = 0 from rfl]; rfl⟩
    wp_for IH
    wp_if_destruct
    · have Hlt' : sint.Z n < sint.Z sl.len := by
        first | exact Hif | exact of_decide_eq_true (go.intoVal_inj Hif)
      have Hlt : (sint.Z n).toNat < rs.length := by omega
      have Hx : rs[(sint.Z n).toNat]? = some (rs[(sint.Z n).toNat]'Hlt) :=
        List.getElem?_eq_getElem Hlt
      generalize rs[(sint.Z n).toNat]'Hlt = x at Hx
      have hdrop : rs.drop (sint.nat n) = x :: rs.drop (sint.nat n + 1) := by
        obtain ⟨h, hx⟩ := List.getElem?_eq_some_iff.1 Hx
        exact (List.drop_eq_getElem_cons h).trans (by rw [hx])
      have hst := Hst _ (List.mem_of_getElem? Hx)
      icases ownSlice_elem_acc (sint.Z n) x sl _ rs Hn.1 Hx $$ Hsl with ⟨#Hcr, -⟩
      icases (unicode.Range16.Range16_access_load_Lo _ x DFrac.discard).access_strict
        $$ Hcr with ⟨#HLo, -⟩
      icases (unicode.Range16.Range16_access_load_Hi _ x DFrac.discard).access_strict
        $$ Hcr with ⟨#HHi, -⟩
      icases (unicode.Range16.Range16_access_load_Stride _ x DFrac.discard).access_strict
        $$ Hcr with ⟨#HSt, -⟩
      rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨Hn.1, Hlt'⟩)]
      wp_auto
      rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨Hn.1, Hlt'⟩)]
      wp_auto
      have hcons := Hn.2.2
      rw [hdrop] at hcons
      wp_if_destruct
      · -- below the range: not in the table
        iapply wp_for_post_return
        wp_auto
        have : unicode.lin16 rs r = false := by
          rw [← hcons]; simp only [unicode.lin16, Hif, ↓reduceIte]
        rw [this]
        iapply HΦ
        itrivial
      wp_if_destruct
      · -- in the range: on its stride?
        wp_if_destruct
        · iapply wp_for_post_return
          wp_auto
          have : unicode.lin16 rs r = true := by
            rw [← hcons]
            simp only [unicode.lin16, *, ↓reduceIte, decide_true, Bool.true_or]
          rw [this]
          iapply HΦ
          itrivial
        · simp only [show ¬ uint.Z x.Stride' = 0 by intro h; apply hst; word, ↓reduceIte]
          wp_auto
          iapply wp_for_post_return
          wp_auto
          have : unicode.lin16 rs r = decide ((r - x.Lo') % x.Stride' = W16 0) := by
            rw [← hcons]
            simp only [unicode.lin16, *, ↓reduceIte, decide_false, Bool.false_or]
          rw [this]
          iapply HΦ
          itrivial
      · -- above the range: the next one
        iapply wp_for_post_do
        wp_auto
        iframe
        iexists _, _
        iframe
        ipureintro
        have hn1 : sint.nat (n + W64 1) = sint.nat n + 1 := by word
        refine ⟨by word, by word, ?_⟩
        rw [hn1, ← Hn.2.2, hdrop]
        simp only [unicode.lin16, show ¬ uint.Z r < uint.Z x.Lo' by omega, ↓reduceIte,
          show ¬ uint.Z r ≤ uint.Z x.Hi' by omega]
    · -- past the last range
      have Hif' : ¬ sint.Z n < sint.Z sl.len := by
        first | exact Hif | exact fun h => Hif (by rw [decide_eq_true h])
      have hn0 : ((sint.nat n : Nat) : Int) = sint.Z n := Int.toNat_of_nonneg Hn.1
      have hend : sint.nat n = rs.length := by omega
      try simp only [Hif', decide_false, ↓reduceIte, decide_true]
      try wp_auto
      have : unicode.lin16 rs r = false := by
        rw [← Hn.2.2, hend, List.drop_length]; rfl
      rw [this]
      iapply HΦ
      itrivial
  · wp_if_destruct
    · -- the linear search
      rename_i k_ptr
      irename : (k_ptr ↦ zero_val w64 : IProp GF) => k
      ihave IH : iprop(∃ (n kv : w64),
          "i" ∷ i_ptr ↦ n ∗
          "k" ∷ k_ptr ↦ kv ∗
          "%Hn" ∷ ⌜0 ≤ sint.Z n ∧ sint.Z n ≤ rs.length ∧
            unicode.lin16 (rs.drop (sint.nat n)) r = unicode.lin16 rs r⌝) $$ [i k]
      · iexists _, _
        iframe
        ipureintro
        refine ⟨by word, by word, by rw [show sint.nat (W64 0) = 0 from rfl]; rfl⟩
      wp_for IH
      wp_if_destruct
      · have Hlt' : sint.Z n < sint.Z sl.len := by
          first | exact Hif | exact of_decide_eq_true (go.intoVal_inj Hif)
        have Hlt : (sint.Z n).toNat < rs.length := by omega
        have Hx : rs[(sint.Z n).toNat]? = some (rs[(sint.Z n).toNat]'Hlt) :=
          List.getElem?_eq_getElem Hlt
        generalize rs[(sint.Z n).toNat]'Hlt = x at Hx
        have hdrop : rs.drop (sint.nat n) = x :: rs.drop (sint.nat n + 1) := by
          obtain ⟨h, hx⟩ := List.getElem?_eq_some_iff.1 Hx
          exact (List.drop_eq_getElem_cons h).trans (by rw [hx])
        have hst := Hst _ (List.mem_of_getElem? Hx)
        icases ownSlice_elem_acc (sint.Z n) x sl _ rs Hn.1 Hx $$ Hsl with ⟨#Hcr, -⟩
        icases (unicode.Range16.Range16_access_load_Lo _ x DFrac.discard).access_strict
          $$ Hcr with ⟨#HLo, -⟩
        icases (unicode.Range16.Range16_access_load_Hi _ x DFrac.discard).access_strict
          $$ Hcr with ⟨#HHi, -⟩
        icases (unicode.Range16.Range16_access_load_Stride _ x DFrac.discard).access_strict
          $$ Hcr with ⟨#HSt, -⟩
        rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨Hn.1, Hlt'⟩)]
        wp_auto
        rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨Hn.1, Hlt'⟩)]
        wp_auto
        have hcons := Hn.2.2
        rw [hdrop] at hcons
        wp_if_destruct
        · -- below the range: not in the table
          iapply wp_for_post_return
          wp_auto
          have : unicode.lin16 rs r = false := by
            rw [← hcons]; simp only [unicode.lin16, Hif, ↓reduceIte]
          rw [this]
          iapply HΦ
          itrivial
        wp_if_destruct
        · -- in the range: on its stride?
          wp_if_destruct
          · iapply wp_for_post_return
            wp_auto
            have : unicode.lin16 rs r = true := by
              rw [← hcons]
              simp only [unicode.lin16, *, ↓reduceIte, decide_true, Bool.true_or]
            rw [this]
            iapply HΦ
            itrivial
          · simp only [show ¬ uint.Z x.Stride' = 0 by intro h; apply hst; word, ↓reduceIte]
            wp_auto
            iapply wp_for_post_return
            wp_auto
            have : unicode.lin16 rs r = decide ((r - x.Lo') % x.Stride' = W16 0) := by
              rw [← hcons]
              simp only [unicode.lin16, *, ↓reduceIte, decide_false, Bool.false_or]
            rw [this]
            iapply HΦ
            itrivial
        · -- above the range: the next one
          iapply wp_for_post_do
          wp_auto
          iframe
          iexists _, _
          iframe
          ipureintro
          have hn1 : sint.nat (n + W64 1) = sint.nat n + 1 := by word
          refine ⟨by word, by word, ?_⟩
          rw [hn1, ← Hn.2.2, hdrop]
          simp only [unicode.lin16, show ¬ uint.Z r < uint.Z x.Lo' by omega, ↓reduceIte,
            show ¬ uint.Z r ≤ uint.Z x.Hi' by omega]
      · -- past the last range
        have Hif' : ¬ sint.Z n < sint.Z sl.len := by
          first | exact Hif | exact fun h => Hif (by rw [decide_eq_true h])
        have hn0 : ((sint.nat n : Nat) : Int) = sint.Z n := Int.toNat_of_nonneg Hn.1
        have hend : sint.nat n = rs.length := by omega
        try simp only [Hif', decide_false, ↓reduceIte, decide_true]
        try wp_auto
        have : unicode.lin16 rs r = false := by
          rw [← Hn.2.2, hend, List.drop_length]; rfl
        rw [this]
        iapply HΦ
        itrivial
    · -- the binary search: excluded by the premise
      exfalso; rcases Hlin with h | h <;> word

end proof

end Perennial
