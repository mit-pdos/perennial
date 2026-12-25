/-
The proof of `time.leadingFraction`.
-/
module

public import Perennial.Spec.time.leadingFraction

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

theorem time.leadingFraction.wp_proof :
    time.leadingFraction.spec (GF := GF) (hG := hG) := by
  intro s
  wp_start
  wp_auto
  ihave HI : (∃ (j : Nat) (ov : Bool) (x scale : w64), "i" ∷ i_ptr ↦ W64 (j : Int) ∗
      "x" ∷ x_ptr ↦ x ∗ "scale" ∷ scale_ptr ↦ scale ∗ "overflow" ∷ overflow_ptr ↦ ov ∗
      "%Hj" ∷ ⌜j ≤ s.length ∧ (∀ c ∈ s.take j, time.isDecDigit c = true) ∧
        (j ≤ 15 ∨ time.digitsNat (s.take j) = 0 →
          ov = false ∧ x = W64 (time.digitsNat (s.take j) : Int)) ∧
        (j ≤ 15 → ieee754.binary64.decode scale = .finite false ((10 ^ j : Nat) : Rat))⌝ :
      IProp GF) $$ [i x scale overflow]
  · iexists 0, _, _, _
    iframe
    ipureintro
    exact ⟨Nat.zero_le _, by simp, by simp; rfl, fun _ => by decide +kernel⟩
  wp_for HI
  obtain ⟨Hj1, Hj2, Hj3, Hj4⟩ := Hj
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
      rw [h1, h2, List.length_take_of_le Hj1]
      exact ⟨rfl, fun h => (Hj3 h).2, Hj4⟩
    wp_if_destruct
    · wp_for_post
      wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %-
      rw [ite_eq_left (by word), time.slice_to_end s j Hj1 Hl]
      wp_auto
      obtain ⟨h1, h2⟩ := Hstop (Bool.eq_false_iff.2 fun h => by have := Hdig.1 h; revert Hif; word)
      iapply HΦ
      ipureintro
      rw [h1, h2, List.length_take_of_le Hj1]
      exact ⟨rfl, fun h => (Hj3 h).2, Hj4⟩
    rename_i Hc1 Hc2
    have Hd : time.isDecDigit c = true := Hdig.2 (by revert Hc1 Hc2; word)
    obtain ⟨Htk, Hall⟩ := time.take_succ_all s j c Hc Hj2 Hd
    have Hsn : time.digitsNat (s.take (j + 1)) = time.digitsNat (s.take j) * 10 + (c.toNat - 48) := by
      rw [Htk, time.digitsNat_snoc]
    have Hdr := Hdig.1 Hd
    -- few digits, or zeros: no overflow so far, nor at this digit
    have Hsmall : (j + 1 ≤ 15 ∨ time.digitsNat (s.take (j + 1)) = 0) →
        ov = false ∧ x = W64 (time.digitsNat (s.take j) : Int) ∧
          time.digitsNat (s.take j) ≤ 1000000000000000 := by
      intro h
      obtain ⟨h1, h2⟩ := Hj3 (by omega)
      refine ⟨h1, h2, ?_⟩
      rcases h with h | h
      · have hlt := time.digitsNat_lt _ Hj2
        rw [List.length_take_of_le Hj1] at hlt
        have : 10 ^ j ≤ 10 ^ 15 := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      · omega
    have Hi : W64 (j : Int) + W64 1 = W64 ((j + 1 : Nat) : Int) := by word
    cases ov
    rotate_left
    · -- overflowed before
      wp_auto
      wp_for_post
      iframe
      iexists j + 1, true, x, scale
      rw [Hi]
      iframe
      ipureintro
      exact ⟨Hlt, Hall, fun h => absurd (Hsmall h).1 (by decide),
        fun h => absurd (Hsmall (.inl h)).1 (by decide)⟩
    wp_auto
    wp_if_destruct
    · have Hno : ¬ (j + 1 ≤ 15 ∨ time.digitsNat (s.take (j + 1)) = 0) := by
        intro h
        obtain ⟨-, h2, h3⟩ := Hsmall h
        revert Hif; rw [h2]; word
      wp_for_post
      iframe
      iexists j + 1, true, x, scale
      rw [Hi]
      iframe
      ipureintro
      exact ⟨Hlt, Hall, fun h => absurd h Hno, fun h => absurd (.inl h) Hno⟩
    have Hx : (j + 1 ≤ 15 ∨ time.digitsNat (s.take (j + 1)) = 0) →
        x * W64 10 + W64 (uint.Z c) - W64 48 = W64 (time.digitsNat (s.take (j + 1)) : Int) := by
      intro h
      obtain ⟨-, h2, h3⟩ := Hsmall h
      rw [h2, Hsn]; word
    wp_if_destruct
    · have Hno : ¬ (j + 1 ≤ 15 ∨ time.digitsNat (s.take (j + 1)) = 0) := by
        intro h
        obtain ⟨-, h2, h3⟩ := Hsmall h
        revert Hif; rw [Hx h]; word
      wp_for_post
      iframe
      iexists j + 1, true, x, scale
      rw [Hi]
      iframe
      ipureintro
      exact ⟨Hlt, Hall, fun h => absurd h Hno, fun h => absurd (.inl h) Hno⟩
    wp_apply wp_float64_mul as %z %Hz
    wp_for_post
    iframe
    iexists j + 1, false, _, z
    rw [Hi]
    iframe
    ipureintro
    refine ⟨Hlt, Hall, fun h => ⟨rfl, Hx h⟩, fun h => ?_⟩
    have h10 : ieee754.binary64.decode (W64 4621819117588971520) = .finite false ((10 : Nat) : Rat) := by
      decide +kernel
    have hp : 10 ^ (j + 1) ≤ 10 ^ 15 := Nat.pow_le_pow_right (by decide) h
    rw [Nat.pow_succ] at hp ⊢
    exact ieee754.float64Mul_natCast (Hj4 (by omega)) h10 Hz (by omega)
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
    rw [h1, h2, List.length_take_of_le Hj1]
    exact ⟨rfl, fun h => (Hj3 h).2, Hj4⟩

end proof

end Perennial
