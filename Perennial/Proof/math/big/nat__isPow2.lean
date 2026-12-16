/-
The proof of `math/big.nat.isPow2`.
-/
module

public import Perennial.Spec.math.big.nat__isPow2
public import Perennial.Proof.math.big.PowerTest
public import Perennial.Proof.math.big.WordBounds
public import Perennial.Spec.math.bits.TrailingZeros

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : math.big.Assumptions]

theorem math.big.nat.isPow2.wp_proof
    (wp_TrailingZeros : math.bits.TrailingZeros.spec (GF := GF) (hG := hG)) :
    math.big.nat.isPow2.spec (GF := GF) (hG := hG) := fun s ws dq hn hne => by
  wp_start as Hs
  ihave %hl := ownSlice_len $$ Hs
  ihave %hb := words_bound s dq ws $$ Hs
  unfold maxAddr at hb
  have hlen : (ws.length : _root_.Int) = sint.Z s.len := by rw [hl.1]; word
  wp_auto
  ihave HI : (∃ j : w64, "i" ∷ i_ptr ↦ j ∗
      "%Hj" ∷ ⌜j.toNat < ws.length ∧ (natValue ws).trailingZeros =
        j.toNat * 64 + (natValue (ws.drop j.toNat)).trailingZeros ∧
        natValue ws = 2^(j.toNat*64) * natValue (ws.drop j.toNat)⌝ : IProp GF) $$ [i]
  · iexists (zero_val w64)
    iframe
    ipureintro
    rw [show (zero_val w64).toNat = 0 from rfl]
    exact ⟨by cases ws <;> simp at hne ⊢, by simp⟩
  wp_for HI
  have hj : sint.Z j = j.toNat := by word
  have hi : 0 ≤ sint.Z j ∧ sint.Z j < sint.Z s.len := by omega
  let v := ws[j.toNat]'Hj.1
  have hv : ws[(sint.Z j).toNat]? = some v := by
    rw [hj, Int.toNat_natCast]
    exact List.getElem?_eq_getElem Hj.1
  have hd : ws.drop j.toNat = v :: ws.drop (j.toNat + 1) := List.drop_eq_getElem_cons Hj.1
  rw [ite_eq_left hi]
  wp_apply wp_load_slice_index s (sint.Z j) ws dq v hi.1 $$ [Hs] as Hs
  · iframe; ipureintro; exact hv
  rw [if_decide_bool_eq_true]
  by_cases he : v = W64 0
  · simp only [decide_eq_true he, ↓reduceIte]
    wp_auto
    wp_for_post
    iframe
    iexists (j + W64 1)
    iframe
    ipureintro
    have hnorm : natNormalized (ws.drop j.toNat) := by
      rw [natNormalized, List.getLast?_drop, ite_eq_right (by omega)]
      exact hn
    rw [hd, he] at hnorm
    have htail : ws.drop (j.toNat + 1) ≠ [] := by
      intro h
      simp [h, natNormalized] at hnorm
    have hpos := natValue_pos _ htail (by
      rw [natNormalized, List.getLast?_drop]
      split
      · simp
      · exact hn)
    rw [show (j + W64 1).toNat = j.toNat + 1 by word]
    have : (ws.drop (j.toNat + 1)).length ≠ 0 := fun h => htail (List.eq_nil_of_length_eq_zero h)
    rw [List.length_drop] at this
    refine ⟨by omega, ?_, ?_⟩
    · rw [Hj.2.1, hd, he, trailing_zero _ (by omega)]; omega
    rw [Hj.2.2, hd, he, natValue, show uint.Z (W64 0) = 0 from rfl, Int.zero_add,
      Nat.add_mul, Nat.one_mul, Int.pow_add, Int.mul_assoc]
  simp only [decide_eq_false he, Bool.false_eq_true, _root_.decide_true, ↓reduceIte]
  wp_auto
  have test := magnitude_power_test ws j.toNat v hn Hj.1 he hd Hj.2.2 Hj.2.1
  wp_if_destruct
  · have last : (s.len - W64 1).toNat = ws.length - 1 := by word
    rw [ite_eq_left hi]
    wp_apply wp_load_slice_index s (sint.Z (s.len - W64 1)) ws dq v hi.1 $$ [Hs] as Hs
    · iframe; ipureintro; exact hv
    try wp_auto
    rw [ite_eq_left hi]
    wp_apply wp_load_slice_index s (sint.Z (s.len - W64 1)) ws dq v hi.1 $$ [Hs] as Hs
    · iframe; ipureintro; exact hv
    wp_if_destruct
    · rw [ite_eq_left hi]
      wp_apply wp_load_slice_index s (sint.Z (s.len - W64 1)) ws dq v hi.1 $$ [Hs] as Hs
      · iframe; ipureintro; exact hv
      wp_apply wp_TrailingZeros v as %t %ht
      have h := ht.2.2 he
      obtain ⟨heq, hlt⟩ := trailing_nonzero v (ws.drop ((s.len - W64 1).toNat + 1)) he
      iapply HΦ
      iframe
      ipureintro
      refine ⟨by simp only [test, last, Hif, and_self], ?_⟩
      simp only [↓reduceIte]
      rw [Hj.2.1, hd, heq, h]
      word
    iapply HΦ
    iframe
    ipureintro; simp only [test, last, Hif, Bool.false_eq_true, and_false, ↓reduceIte, iff_self, and_self]
  have last : j.toNat ≠ ws.length - 1 := by word
  iapply HΦ
  iframe
  ipureintro; simp only [test, last, Bool.false_eq_true, false_and, ↓reduceIte, iff_self, and_self]

end proof

end Perennial
