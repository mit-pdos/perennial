/-
The proof of `math/big.Int.Bit`.
-/
module

public import Perennial.Spec.math.big.Int__Bit
public import Perennial.Spec.math.big.nat__bit
public import Perennial.Spec.math.big.nat__sub
public import Perennial.Proof.math.big.Fractional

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

theorem math.big.Int.Bit.wp_frac (dq : DFrac)
    (wp_bit : math.big.nat.bit.spec (GF := GF) (hG := hG))
    (wp_sub : math.big.nat.sub.spec (GF := GF) (hG := hG)) :
    math.big.Int.Bit.fracSpec (GF := GF) (hG := hG) dq := fun p x i hi => by
  wp_start as Hp
  unfold ownInt
  icases Hp with ⟨%a, %ws, Hp, Hs, Hc, %hx, %hn, %hz⟩
  icases readIntHeader _ _ _ $$ Hp with ⟨Hpn, Hpa, Hpc⟩
  ihave %hl := ownSlice_len $$ Hs
  wp_auto
  wp_if_destruct
  · have he : bitAt x (W64 0).toNat = bitAt (natValue ws) 0 := by
      change bitAt x 0 = _
      simp only [bitAt, Int.pow_zero, Int.ediv_one]
      split at hx <;> omega
    rw [he]
    wp_if_destruct
    · have hj : 0 < ws.length := by rw [hl.1]; word
      rw [ite_eq_left (by word)]
      wp_apply wp_load_slice_index a.abs' (sint.Z (W64 0)) ws _ ws[0] (by decide) $$ [Hs] as Hs
      · iframe; ipureintro; exact List.getElem?_eq_getElem hj
      have h := bitAt_word ws 0 0 (by decide)
      rw [List.getElem?_eq_getElem hj, Option.getD_some] at h
      change bitAt (natValue ws) 0 = _ at h
      have hw := word_bit ws[0] (W64 0)
      rw [BitVec.ushiftRight_eq', show (W64 0).toNat = 0 from rfl, BitVec.ushiftRight_zero] at hw
      wp_auto
      rw [h, hw]
      ihave Hp := Hpc $$ Hpn Hpa
      iapply HΦ
      iexists a, ws
      iframe
      ipureintro
      exact ⟨hx, hn, hz⟩
    have he' : ws = [] := List.eq_nil_of_length_eq_zero (by rw [hl.1]; word)
    rw [show bitAt (natValue ws) 0 = 0 by rw [he']; rfl]
    ihave Hp := Hpc $$ Hpn Hpa
    iapply HΦ
    iexists a, ws
    iframe
    ipureintro
    exact ⟨hx, hn, hz⟩
  rw [decide_eq_false (show ¬sint.Z i < sint.Z (W64 0) by word)]
  wp_auto
  cases ha : a.neg'
  · simp only [ha, Bool.false_eq_true, ↓reduceIte] at hx
    wp_auto
    wp_method_call
    wp_auto
    wp_apply wp_bit a.abs' ws _ i $$ Hs as Hs
    rw [hx]
    ihave Hp := Hpc $$ Hpn Hpa
    iapply HΦ
    iexists a, ws
    iframe
    ipureintro
    simp [ha, hn]
  icases natOne_of_init $$ Hpkg with ⟨%one, #Hone, #Hwords⟩
  wp_auto
  have hp := natValue_pos ws (fun h => by have := hz h; simp [ha] at this) hn
  have no : natNormalized [W64 1] := by unfold natNormalized; decide
  have vo : natValue [W64 1] = 1 := rfl
  have sub := wp_sub slice.nil a.abs' one [] ws [W64 1] (some dq) (some DFrac.discard)
    (by simp [sameInput]) (by simp [sameInput]) hn no (by omega)
  simp only [operand] at sub
  wp_apply sub $$ [Hs] as %t ⟨%vs, Ht, -, -, Hs, -, %hv⟩
  · iframe Hs Hwords
    isplitr
    · iapply ownSlice_nil
    iapply ownSliceCap_nil
  wp_method_call
  wp_auto
  wp_apply wp_bit t vs _ i $$ Ht as -
  have he : x = -natValue ws := by simpa [ha] using hx
  rw [he, bitAt_neg _ hp, hv.2, vo]
  have flip (v : _root_.Int) : W64 (v % 2) ^^^ W64 1 = W64 (1 - v % 2) := by
    rcases (show v % 2 = 0 ∨ v % 2 = 1 by omega) with h | h <;> rw [h] <;> rfl
  unfold bitAt
  rw [flip]
  ihave Hp := Hpc $$ Hpn Hpa
  iapply HΦ
  iexists a, ws
  iframe
  ipureintro
  exact ⟨by simp [ha], hn, hz⟩

theorem math.big.Int.Bit.wp_proof
    (wp_bit : math.big.nat.bit.spec (GF := GF) (hG := hG))
    (wp_sub : math.big.nat.sub.spec (GF := GF) (hG := hG)) :
    math.big.Int.Bit.spec (GF := GF) (hG := hG) :=
  math.big.Int.Bit.wp_frac (.own 1) wp_bit wp_sub

end proof

end Perennial
