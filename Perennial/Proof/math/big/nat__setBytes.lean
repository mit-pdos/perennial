/-
The proof of `math/big.nat.setBytes`.
-/
module

public import Perennial.Spec.math.big.nat__setBytes
public import Perennial.Proof.math.big.Make
public import Perennial.Spec.math.big.bigEndianWord
public import Perennial.Proof.math.big.Normalize
public import Perennial.Proof.math.big.Decode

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

theorem math.big.nat.setBytes.wp_proof
    (wp_make : math.big.nat.make.spec (GF := GF) (hG := hG))
    (wp_bigEndianWord : math.big.bigEndianWord.spec (GF := GF) (hG := hG))
    (wp_norm : math.big.nat.norm.spec (GF := GF) (hG := hG)) :
    math.big.nat.setBytes.spec (GF := GF) (hG := hG) := fun s ws b bs dq => by
  have wp_make := math.big.wp_make_owned wp_make
  wp_start as ⟨Hs, Hc, Hb⟩
  ihave %hl := ownSlice_len $$ Hb
  ihave %hw := ownSlice_wf $$ Hb
  ihave %hb := byte_buffer_bound b bs dq $$ Hb
  unfold maxAddr at hb
  wp_auto
  wp_method_call
  wp_auto
  let n := BitVec.sdiv (b.len + W64 8 - W64 1) (W64 8)
  have lb : (bs.length : _root_.Int) = sint.Z b.len := by rw [hl.1]; word
  have hn : sint.Z n = (sint.Z b.len + 7) / 8 := by unfold n; word
  wp_apply wp_make s ws n (by omega) (.inr (by omega)) s rfl rfl $$ [$Hs $Hc]
    as %z ⟨%zs, Hz, Hzc, -, -, %hr⟩
  ihave %hz := ownSlice_len $$ Hz
  have lz : zs.length = (bs.length + 7) / 8 := by rw [hz.1, hr.1]; word
  ihave HI : (∃ (i k : w64) (rs : List w64),
      "i" ∷ i_ptr ↦ i ∗ "k" ∷ k_ptr ↦ k ∗ "Hz" ∷ z ↦* rs ∗
      "%Hi" ∷ ⌜0 ≤ sint.Z i ∧ 0 ≤ sint.Z k ∧ sint.Z i + 8 * sint.Z k = sint.Z b.len ∧
        rs.length = zs.length ∧ byteValue bs =
          natValue (rs.take (sint.nat k)) + radix (sint.nat k) * byteValue (bs.take (sint.nat i))⌝ :
      IProp GF) $$ [i k Hz]
  · iexists b.len, W64 0, zs
    iframe
    ipureintro
    refine ⟨hw.1, by decide, by word, rfl, ?_⟩
    rw [← hl.1, List.take_length]
    simp [sint.nat, natValue, radix]
  wp_for HI
  wp_if_destruct
  · obtain ⟨hi, hk, he, lr, hv⟩ := Hi
    have hsub : 0 ≤ sint.Z (i - W64 8) ∧ sint.Z (i - W64 8) ≤ sint.Z i ∧
        sint.Z i ≤ sint.Z b.len := by word
    have hi' : sint.nat i ≤ bs.length := by word
    have h8 : 8 ≤ sint.nat i := by word
    have hd : sint.nat (i - W64 8) = sint.nat i - 8 := by word
    rw [ite_eq_left (by word)]
    icases (ownSlice_slice _ _ b dq bs hsub).1 $$ Hb with ⟨Hl, Hm, Hh⟩
    wp_apply wp_bigEndianWord _ _ _ (by
      rw [subslice, List.length_drop, List.length_take, hd]; omega) $$ Hm as %w ⟨Hm, %hval⟩
    ihave Hb := (ownSlice_slice _ _ b dq bs hsub).2 $$ [$Hl $Hm $Hh]
    have hidx : 0 ≤ sint.Z k ∧ sint.Z k < sint.Z z.len := by rw [hr.1]; word
    have hk' : sint.nat k < rs.length := by word
    rw [ite_eq_left hidx]
    wp_apply wp_store_slice_index z (sint.Z k) rs w $$ [Hz] as Hz
    · iframe; ipureintro; word
    wp_for_post
    iframe
    iexists i - W64 8, k + W64 1, rs.set (sint.nat k) w
    iframe
    ipureintro
    refine ⟨by word, by word, by word, by simp [lr], ?_⟩
    rw [show sint.nat (k + W64 1) = sint.nat k + 1 by word, natValue_store_step _ _ _ hk',
      radix_succ, hval, hd]
    rw [decode_chunk _ _ hi' h8] at hv
    grind
  obtain ⟨hi, hk, he, lr, hv⟩ := Hi
  have hi' : sint.nat i < 8 := by word
  have hib : sint.nat i ≤ bs.length := by word
  wp_if_destruct
  · ihave HJ : (∃ (j d t : w64),
        "i" ∷ i_ptr ↦ j ∗ "d" ∷ d_ptr ↦ d ∗ "s" ∷ s_ptr ↦ t ∗
        "%Hj" ∷ ⌜0 ≤ sint.Z j ∧ sint.nat j ≤ sint.nat i ∧
          t.toNat + 8 * sint.nat j = 8 * sint.nat i ∧ uint.Z d < 2 ^ t.toNat ∧
          byteValue (bs.take (sint.nat i)) =
            uint.Z d + 2 ^ t.toNat * byteValue (bs.take (sint.nat j))⌝ : IProp GF) $$ [i d s]
    · iexists i, zero_val w64, W64 0
      iframe
      ipureintro
      refine ⟨hi, by omega, by word, by decide, ?_⟩
      simp [show uint.Z (zero_val w64) = 0 from rfl]
    wp_for HJ
    wp_if_destruct
    · obtain ⟨hj, hji, ht, hd, hval⟩ := Hj
      let l := sint.nat (j - W64 1)
      have hl' : l + 1 = sint.nat j := by unfold l; word
      have hlt : l < bs.length := by omega
      have ht' : t.toNat ≤ 56 := by omega
      let a := bs[l]
      rw [ite_eq_left (by word)]
      wp_apply wp_load_slice_index b (sint.Z (j - W64 1)) bs dq a (by word) $$ [Hb] as Hb
      · iframe; ipureintro; exact List.getElem?_eq_getElem hlt
      wp_for_post
      iframe
      iexists j - W64 1, d ||| (W64 (uint.Z a) <<< t), t + W64 8
      iframe
      ipureintro
      obtain ⟨hnew, hbound⟩ := insert_byte d a t ht' hd
      rw [show (t + W64 8).toNat = t.toNat + 8 by word]
      refine ⟨by word, by word, by word, hbound, ?_⟩
      rw [← hl', decode_byte _ _ hlt] at hval
      rw [hnew, Int.pow_add]
      change _ = _ + _ * byteValue (bs.take l)
      unfold a
      grind
    obtain ⟨hj, _, _, _, hval⟩ := Hj
    rw [show sint.nat j = 0 by word, List.take_zero, show byteValue [] = 0 from rfl,
      Int.mul_zero, Int.add_zero] at hval
    rw [hval] at hv
    have hlen : rs.length = sint.nat k + 1 := by word
    have hidx : 0 ≤ sint.Z (z.len - W64 1) ∧ sint.Z (z.len - W64 1) < sint.Z z.len := by
      rw [hr.1]; word
    rw [ite_eq_left hidx]
    wp_apply wp_store_slice_index z (sint.Z (z.len - W64 1)) rs d $$ [Hz] as Hz
    · iframe; ipureintro; word
    wp_method_call
    wp_auto
    wp_apply math.big.wp_norm_owned wp_norm z _ $$ [$Hz $Hzc] as %r ⟨%vs, Hr, Hrc, %hnorm⟩
    iapply HΦ
    iexists vs
    iframe
    ipureintro
    refine ⟨hnorm.2.2.1, ?_⟩
    rw [hnorm.2.2.2, show (sint.Z (z.len - W64 1)).toNat = sint.nat k by rw [hr.1]; word,
      ← List.take_length (l := rs.set (sint.nat k) d), List.length_set, hlen,
      natValue_store_step _ _ _ (by omega)]
    exact hv.symm
  have hlen : rs.length = sint.nat k := by word
  rw [show sint.nat i = 0 by word, List.take_zero, show byteValue [] = 0 from rfl,
    Int.mul_zero, Int.add_zero, ← hlen, List.take_length] at hv
  wp_method_call
  wp_auto
  wp_apply math.big.wp_norm_owned wp_norm z _ $$ [$Hz $Hzc] as %r ⟨%vs, Hr, Hrc, %hnorm⟩
  iapply HΦ
  iexists vs
  iframe
  ipureintro
  exact ⟨hnorm.2.2.1, hnorm.2.2.2.trans hv.symm⟩

end proof

end Perennial
