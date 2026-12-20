/-
The proof of `math/big.nat.sticky`.
-/
module

public import Perennial.Spec.math.big.nat__sticky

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

theorem math.big.nat.sticky.wp_proof :
    math.big.nat.sticky.spec (GF := GF) (hG := hG) := fun s ws dq i norm => by
  wp_start as Hs
  ihave %hl := ownSlice_len $$ Hs
  ihave %hw := ownSlice_wf $$ Hs
  wp_auto
  let j := i / W64 64
  let r := i % W64 64
  have hj : j.toNat = i.toNat / 64 := by rw [BitVec.toNat_udiv]; rfl
  have hr : r.toNat = i.toNat % 64 := by rw [BitVec.toNat_umod]; rfl
  have split : 64*j.toNat + r.toNat = i.toNat := by rw [hj,hr,Nat.div_add_mod]
  wp_if_destruct
  · have le : ws.length ≤ j.toNat := by word
    have lt := natValue_lt_radix ws
    rw [radix,← Int.pow_mul] at lt
    have fit : natValue ws < 2^i.toNat :=
      Int.lt_of_lt_of_le lt (by
        rw [← show ((2^(64*ws.length) : Nat) : Int) = 2^(64*ws.length) by simp,
          ← show ((2^i.toNat : Nat) : Int) = 2^i.toNat by simp]
        exact Int.ofNat_le.mpr (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [Int.emod_eq_of_lt (natValue_nonneg _) fit]
    wp_if_destruct
    · have nil : ws = [] := List.eq_nil_of_length_eq_zero (by word)
      subst ws
      simp only [natValue,↓reduceIte]
      iapply HΦ; iframe
    have pos := natValue_pos ws (fun h => by subst ws; simp only [List.length_nil] at hl; word) norm
    rw [ite_eq_right (by omega)]
    iapply HΦ; iframe
  have lt : j.toNat < ws.length := by word
  have hzero := sticky_zero ws j.toNat r lt (by omega)
  rw [split] at hzero
  rw [ite_eq_left (show 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z j ∧ sint.Z j ≤ sint.Z s.cap by word)]
  wp_auto
  ihave HI : (∃ (k v : w64), "i" ∷ i_ptr ↦ k ∗ "x" ∷ x_ptr ↦ v ∗
      "%inv" ∷ ⌜k.toNat ≤ j.toNat ∧ natValue (ws.take k.toNat) = 0⌝ : IProp GF) $$ [i x]
  · iexists W64 0,zero_val w64; iframe; ipureintro; exact ⟨Nat.zero_le _,rfl⟩
  wp_for HI
  obtain ⟨le,hk⟩ := inv
  rw [show i / W64 64 - W64 0 = j by unfold j; word]
  by_cases more : sint.Z k < sint.Z j
  · rw [decide_eq_true more,ite_eq_left rfl]
    wp_auto
    have idx : k.toNat < ws.length := by word
    let w := ws[k.toNat]
    have get : ws[(sint.Z k).toNat]? = some w := by
      rw [show (sint.Z k).toNat = k.toNat by word]; exact List.getElem?_eq_getElem idx
    rw [ite_eq_left (show 0 ≤ sint.Z k ∧ sint.Z k < sint.Z (i / W64 64 - W64 0) by word)]
    rw [show sliceIndexRef w64 (sint.Z k) (slice.slice s w64 (W64 0) j) = sliceIndexRef w64 (sint.Z k) s by
      simp only [sliceIndexRef, slice.slice, show sint.Z (W64 0) = 0 from rfl, go.arrayIndexRef_0]]
    wp_apply wp_load_slice_index s (sint.Z k) ws dq w (by word) $$ [Hs] as Hs
    · iframe; ipureintro; exact get
    have step := natValue_take_step ws k.toNat w (List.getElem?_eq_getElem idx)
    by_cases zero : w = W64 0
    · rw [decide_eq_true zero]; wp_auto
      wp_for_post; iframe
      iexists k+W64 1,w; iframe; ipureintro
      rw [show (k+W64 1).toNat = k.toNat+1 by word,step,hk,zero,show uint.Z (W64 0) = 0 by decide,
        Int.mul_zero,Int.zero_add]
      exact ⟨by word,rfl⟩
    rw [decide_eq_false zero]; wp_auto
    have kj : k.toNat < j.toNat := by word
    have nz : natValue ws % 2^i.toNat ≠ 0 := by
      intro h
      have hp := (hzero.mp h).1
      have hl := take_mod (ws.take j.toNat) (k.toNat+1) (by rw [List.length_take]; omega)
      rw [hp,Int.zero_emod,List.take_take,Nat.min_eq_left (by omega),step,hk,Int.zero_add] at hl
      have hr : 0 < radix k.toNat := Int.pow_pos (by decide)
      have hw := (Int.mul_eq_zero.mp hl).resolve_left (Int.ne_of_gt hr)
      word
    rw [ite_eq_right nz]; wp_for_post; iapply HΦ; iframe
  rw [decide_eq_false more,ite_eq_right (show ¬false = true by decide)]
  try rw [ite_eq_right (show ¬false = true by decide)]
  wp_auto

  have eq : k.toNat = j.toNat := by word
  rw [eq] at hk
  rw [ite_eq_left (show 0 ≤ sint.Z j ∧ sint.Z j < sint.Z s.len by word)]
  wp_apply wp_load_slice_index s (sint.Z j) ws dq ws[j.toNat] (by word) $$ [Hs] as Hs
  · iframe; ipureintro
    rw [show (sint.Z j).toNat = j.toNat by word]; exact List.getElem?_eq_getElem lt
  by_cases zero : ws[j.toNat] <<< (W64 64-r) = W64 0
  · rw [decide_eq_true zero,ite_eq_left (hzero.mpr ⟨hk,zero⟩)]
    wp_auto
    iapply HΦ; iframe
  rw [decide_eq_false zero,ite_eq_right (fun h => zero (hzero.mp h).2)]
  wp_auto
  iapply HΦ; iframe

end proof

end Perennial
