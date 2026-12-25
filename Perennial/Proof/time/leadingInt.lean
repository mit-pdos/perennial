/-
The proof of `time.leadingInt`.
-/
module

public import Perennial.Spec.time.leadingInt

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

theorem time.leadingInt.wp_proof :
    time.leadingInt.spec (GF := GF) (hG := hG) := by
  intro s
  wp_start
  ihave ⟨%lerr, #Hlerr⟩ := time.isPkgInit_errLeadingInt $$ Hpkg
  wp_auto
  ihave HI : (∃ (j : Nat), "i" ∷ i_ptr ↦ W64 (j : Int) ∗
      "x" ∷ x_ptr ↦ W64 (time.digitsNat (s.take j) : Int) ∗
      "%Hj" ∷ ⌜j ≤ s.length ∧ (∀ c ∈ s.take j, time.isDecDigit c = true) ∧
        time.digitsNat (s.take j) ≤ 2 ^ 63⌝ : IProp GF) $$ [i x]
  · iexists 0
    iframe
    ipureintro; exact ⟨Nat.zero_le _, by simp, by simp⟩
  wp_for HI
  obtain ⟨Hj1, Hj2, Hj3⟩ := Hj
  wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hl
  wp_if_destruct
  · simp only [intoVal_eq_iff, decide_eq_true_eq] at Hif
    have Hlt : j < s.length := by revert Hif; word
    have Hk : sint.nat (W64 (j : Int)) = j := by word
    have Hk0 : 0 ≤ sint.Z (W64 (j : Int)) := by word
    obtain ⟨c, Hc⟩ : ∃ c, s[j]? = some c := ⟨_, List.getElem?_eq_getElem Hlt⟩
    simp only [Hk, Hk0, ↓reduceIte, Hc]
    wp_auto
    have Hstop : time.isDecDigit c = false → s.takeWhile time.isDecDigit = s.take j ∧
        s.dropWhile time.isDecDigit = s.drop j := fun h =>
      time.takeWhile_eq_take s j Hj2 (fun c' h' => by rw [Hc] at h'; cases h'; exact h)
    have Hdig := time.isDecDigit_iff c
    have Hnat : uint.Z c = (c.toNat : Int) := rfl
    wp_if_destruct
    · wp_for_post
      wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %-
      rw [ite_eq_left (by word), time.slice_to_end s j Hj1 Hl]
      wp_auto
      obtain ⟨h1, h2⟩ := Hstop (Bool.eq_false_iff.2 fun h => by have := Hdig.1 h; revert Hif; word)
      iapply HΦ
      ipureintro
      rw [h1, h2, ite_eq_left Hj3]
      exact ⟨rfl, rfl, rfl⟩
    wp_if_destruct
    · wp_for_post
      wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %-
      rw [ite_eq_left (by word), time.slice_to_end s j Hj1 Hl]
      wp_auto
      obtain ⟨h1, h2⟩ := Hstop (Bool.eq_false_iff.2 fun h => by have := Hdig.1 h; revert Hif; word)
      iapply HΦ
      ipureintro
      rw [h1, h2, ite_eq_left Hj3]
      exact ⟨rfl, rfl, rfl⟩
    rename_i Hc1 Hc2
    have Hd : time.isDecDigit c = true := Hdig.2 (by revert Hc1 Hc2; word)
    obtain ⟨Htk, Hall⟩ := time.take_succ_all s j c Hc Hj2 Hd
    have Hsn : time.digitsNat (s.take (j + 1)) = time.digitsNat (s.take j) * 10 + (c.toNat - 48) := by
      rw [Htk, time.digitsNat_snoc]
    have Hmono : time.digitsNat (s.take (j + 1)) ≤ time.digitsNat (s.takeWhile time.isDecDigit) := by
      obtain ⟨q, hq⟩ := time.take_prefix_takeWhile s (j + 1) Hall
      rw [hq]; exact time.digitsNat_le_append _ _
    have Hdr := Hdig.1 Hd
    wp_if_destruct
    · have Hbig : ¬ time.digitsNat (s.takeWhile time.isDecDigit) ≤ 2 ^ 63 := by
        revert Hif; word
      wp_for_post
      iapply HΦ
      ipureintro
      rw [ite_eq_right Hbig]
      exact ⟨rfl, rfl, by simp⟩
    have Hle : time.digitsNat (s.take j) ≤ 922337203685477580 := by revert Hif; word
    have Hx : W64 (time.digitsNat (s.take j) : Int) * W64 10 + W64 (uint.Z c) - W64 48 =
        W64 (time.digitsNat (s.take (j + 1)) : Int) := by rw [Hsn]; word
    rw [Hx]
    wp_if_destruct
    · have Hbig : ¬ time.digitsNat (s.takeWhile time.isDecDigit) ≤ 2 ^ 63 := by
        rename_i Hgt; revert Hgt; word
      wp_for_post
      iapply HΦ
      ipureintro
      rw [ite_eq_right Hbig]
      exact ⟨rfl, rfl, by simp⟩
    wp_for_post
    iframe
    iexists j + 1
    rw [show W64 (j : Int) + W64 1 = W64 ((j + 1 : Nat) : Int) by word]
    iframe
    ipureintro
    refine ⟨Hlt, Hall, ?_⟩
    rename_i Hgt; revert Hgt; word
  · simp only [intoVal_eq_iff, decide_eq_true_eq] at Hif
    have Heq : j = s.length := by revert Hif; word
    subst Heq
    simp only [Int.lt_irrefl, decide_false, Bool.false_eq_true, ↓reduceIte]
    wp_auto
    wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %-
    rw [ite_eq_left (by word), time.slice_to_end s _ Hj1 Hl]
    wp_auto
    obtain ⟨h1, h2⟩ := time.takeWhile_eq_take s s.length Hj2 (by simp)
    iapply HΦ
    ipureintro
    rw [h1, h2, ite_eq_left Hj3]
    exact ⟨rfl, rfl, rfl⟩

end proof

end Perennial
