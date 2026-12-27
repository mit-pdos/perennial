/-
The proof of `time.fmtFrac`. The loop's invariant: the digits still to write in front of those written are the
fraction's (`time.fracDigits`), and `print` says whether any is written.
-/
module

public import Perennial.Spec.time.fmtFrac

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : time.Assumptions]

theorem time.fmtFrac.wp_proof : time.fmtFrac.spec (GF := GF) (hG := hG) := by
  intro a xs v prec hp0 hpl
  wp_start as Ha
  ihave %Hal := ownSlice_len _ _ _ $$ Ha
  obtain ⟨Hal, Hal0⟩ := Hal
  wp_auto
  ihave IH : iprop(∃ (i vc w : w64) (pr : Bool) (ys : List w8), "i" ∷ i_ptr ↦ i ∗
      "v" ∷ v_ptr ↦ vc ∗ "w" ∷ w_ptr ↦ w ∗ "print" ∷ print_ptr ↦ pr ∗ "Ha" ∷ a ↦* ys ∗
      "%Hi" ∷ ⌜ys.length = xs.length ∧ 0 ≤ sint.Z i ∧ sint.Z i ≤ sint.Z prec ∧
        xs.length - sint.Z i ≤ sint.Z w ∧ sint.Z w ≤ xs.length ∧
        uint.nat vc = uint.nat v / 10 ^ sint.nat i ∧ (pr = true ↔ ys.drop (sint.nat w) ≠ []) ∧
        time.fracDigits (uint.nat vc) (sint.nat prec - sint.nat i) (ys.drop (sint.nat w)) =
          time.fracDigits (uint.nat v) (sint.nat prec) []⌝) $$ [i v w print Ha]
  · iexists (W64 0), v, a.len, false, xs
    iframe
    ipureintro
    have hnil : xs.drop (sint.nat a.len) = [] := List.drop_eq_nil_of_le (by word)
    refine ⟨rfl, by decide, hp0, by word, by word, ?_, by simp [hnil], ?_⟩
    · rw [show sint.nat (W64 0) = 0 from rfl]; simp
    · rw [hnil]; rfl
  wp_for IH
  wp_if_destruct
  · -- a digit
    obtain ⟨hys, hi0, hip, hwl, hwu, hvc, hpr, hd⟩ := Hi
    have hi : sint.Z i < sint.Z prec := Hif
    have hv10 : uint.nat (vc / W64 10) = uint.nat v / 10 ^ sint.nat (i + W64 1) := by
      rw [show sint.nat (i + W64 1) = sint.nat i + 1 by word,
        show uint.nat (vc / W64 10) = uint.nat vc / 10 by word, hvc, Nat.pow_succ, Nat.div_div_eq_div_mul]
    have hn : sint.nat prec - sint.nat i = (sint.nat prec - sint.nat (i + W64 1)) + 1 := by word
    rw [hn, time.fracDigits, show uint.nat vc / 10 = uint.nat (vc / W64 10) by word] at hd
    wp_if_destruct
    all_goals (try wp_if_destruct)
    all_goals first
      | -- written at `w - 1`
        (have hcond : ¬ (ys.drop (sint.nat w) = [] ∧ uint.nat vc % 10 = 0) := by
          rintro ⟨h1, h2⟩
          first | exact hpr.1 rfl h1 | exact Hif (by word)
         rw [ite_eq_right hcond] at hd
         have hl1 : 0 ≤ sint.Z (w - W64 1) ∧ sint.Z (w - W64 1) < sint.Z a.len := by
          constructor <;> word
         rw [ite_eq_left hl1]
         obtain ⟨v0, hv0⟩ : ∃ v, ys[(sint.Z (w - W64 1)).toNat]? = some v :=
           ⟨_, List.getElem?_eq_getElem (by word)⟩
         icases ownSlice_elem_acc (V := w8) (sint.Z (w - W64 1)) v0 a _ _ hl1.1 hv0 $$ Ha with ⟨H0, Ha⟩
         wp_auto
         ihave Ha := Ha $$ H0
         wp_for_post
         iframe
         iexists (i + W64 1), (vc / W64 10), (w - W64 1), _, _
         iframe
         ipureintro
         have ht : (ys.set (sint.Z (w - W64 1)).toNat (W8 (uint.Z (vc % W64 10)) + W8 48)).drop (sint.nat (w - W64 1)) =
             W8 (48 + (uint.nat vc % 10 : Nat) : Int) :: ys.drop (sint.nat w) := by
           rw [time.drop_set_pred _ (by word), show (sint.Z (w - W64 1)).toNat + 1 = sint.nat w by word]
           congr 1
           word
         refine ⟨by simp [hys], by word, by word, by word, by word, hv10, ?_, ?_⟩
         · rw [ht]; simp
         · rw [ht]; exact hd)
      | -- not written
        (have hnil : ys.drop (sint.nat w) = [] := by
          by_cases h : ys.drop (sint.nat w) = []
          · exact h
          · exact absurd (hpr.2 h) (by decide)
         rw [ite_eq_left ⟨hnil, by rw [show uint.nat vc % 10 = uint.nat (vc % W64 10) by word, Hif]; rfl⟩] at hd
         wp_for_post
         iframe
         iexists (i + W64 1), (vc / W64 10), w, _, _
         iframe
         ipureintro
         refine ⟨hys, by word, by word, by word, hwu, hv10, by simp [hnil], ?_⟩
         rw [hnil]; exact hd)
  · -- the point
    obtain ⟨hys, hi0, hip, hwl, hwu, hvc, hpr, hd⟩ := Hi
    have hi' : ¬ sint.Z i < sint.Z prec := Hif
    have hin : sint.nat i = sint.nat prec := by word
    rw [hin, Nat.sub_self, time.fracDigits] at hd
    rw [hin] at hvc
    have hlen := congrArg List.length hd
    rw [List.length_drop] at hlen
    wp_if_destruct
    · -- none was written
      have hnil : ys.drop (sint.nat w) = [] := by
        by_cases h : ys.drop (sint.nat w) = []
        · exact h
        · exact absurd (hpr.2 h) (by decide)
      rw [hnil] at hd
      have hw : ys.length - sint.nat w = 0 := by rw [← List.length_drop, hnil]; rfl
      have ht : time.fracText (uint.nat v) (sint.nat prec) = [] := by
        unfold time.fracText; rw [ite_eq_left hd.symm]
      iapply HΦ
      iframe Ha
      ipureintro
      rw [ht]
      exact ⟨hys, by simp only [List.length_nil]; word, hnil, hvc⟩
    · have hne := hpr.1 rfl
      have hpos : 0 < sint.Z w := by
        have : sint.Z i < xs.length := by omega
        omega
      have hl1 : 0 ≤ sint.Z (w - W64 1) ∧ sint.Z (w - W64 1) < sint.Z a.len := by
        constructor <;> word
      rw [ite_eq_left hl1]
      obtain ⟨v0, hv0⟩ : ∃ v, ys[(sint.Z (w - W64 1)).toNat]? = some v :=
        ⟨_, List.getElem?_eq_getElem (by word)⟩
      icases ownSlice_elem_acc (V := w8) (sint.Z (w - W64 1)) v0 a _ _ hl1.1 hv0 $$ Ha with ⟨H0, Ha⟩
      wp_auto
      ihave Ha := Ha $$ H0
      have ht : time.fracText (uint.nat v) (sint.nat prec) = W8 46 :: ys.drop (sint.nat w) := by
        unfold time.fracText; rw [← hd, ite_eq_right hne]
      iapply HΦ
      iframe Ha
      ipureintro
      rw [ht]
      refine ⟨by simp [hys], ?_, ?_, hvc⟩
      · rw [List.length_cons, List.length_drop]; word
      · rw [time.drop_set_pred _ (by word), show (sint.Z (w - W64 1)).toNat + 1 = sint.nat w by word]

end proof

end Perennial
