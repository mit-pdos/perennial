/-
The proof of `math/big.nat.setBit`.
-/
module

public import Perennial.Spec.math.big.nat__setBit
public import Perennial.Proof.math.big.Make
public import Perennial.Proof.math.big.Normalize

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

theorem math.big.nat.setBit.wp_proof
    (wp_make : math.big.nat.make.spec (GF := GF) (hG := hG))
    (wp_norm : math.big.nat.norm.spec (GF := GF) (hG := hG)) :
    math.big.nat.setBit.spec (GF := GF) (hG := hG) := fun s x ws xs d i b ax nx hb => by
  have wp_make := math.big.wp_make_owned wp_make
  wp_start as ⟨Hs, Hc, Hx⟩
  ihave %hx := operand_info s x ws xs d ax $$ [$Hs $Hx]
  have hbnd := hx.2.2
  unfold maxAddr at hbnd
  let j := i / W64 64
  let k := i % W64 64
  have hj : j.toNat = i.toNat / 64 := by unfold j; rw [BitVec.toNat_udiv]; rfl
  have hk : k.toNat = i.toNat % 64 := by unfold k; rw [BitVec.toNat_umod]; rfl
  have hj' : sint.nat j = i.toNat / 64 := by rw [← hj]; unfold j; word
  have lx : sint.nat x.len = xs.length := by word
  wp_auto
  have bj : 0 ≤ sint.Z j ∧ sint.Z j + 5 < 2 ^ 63 := by unfold j; word
  have hzero : zero_val w64 = W64 0 := rfl
  wp_if_destruct
  rotate_left
  focus
    have he : b = W64 1 := by word
    rw [decide_eq_true he]
    wp_auto
    wp_if_destruct
  focus
    wp_method_call
    wp_auto
    let n := j + W64 1
    have hn : sint.nat n = i.toNat / 64 + 1 := by rw [← hj']; unfold n; word
    wp_apply wp_make s ws n (by unfold n; word) (.inr (by unfold n; word)) s rfl rfl $$ [$Hs $Hc]
      as %z ⟨%zs, Hz, Hzc, Ho, -, %hr⟩
    change sint.Z x.len ≤ sint.Z j at Hif
    have lj : xs.length ≤ i.toNat / 64 := by rw [← hj']; word
    ihave %lz := ownSlice_len $$ Hz
    ihave %wz := ownSlice_wf $$ Hz
    have lm : zs.length = i.toNat / 64 + 1 := by rw [lz.1, hr.1, hn]
    have bx : 0 ≤ sint.Z x.len ∧ sint.Z x.len ≤ sint.Z z.len := by rw [hr.1]; unfold n; word
    rw [ite_eq_left (And.intro bx.1 (And.intro bx.2 wz.2))]
    icases (ownSlice_split_all x.len z _ zs bx).1 $$ Hz with ⟨Hp, Ht⟩
    wp_apply wp_slice_clear $$ Ht as Ht
    have lp : (zs.take (sint.nat x.len)).length = sint.nat x.len := by
      rw [List.length_take]; omega
    ihave Hz := combine_words z x.len _ _ lp bx $$ [$Hp $Ht]
    icases split_old_words s ws n $$ Ho with ⟨Ho, -⟩
    icases operand_resize s x z ws xs zs d n ax (by omega) hr.2 $$ [$Hx $Ho] with ⟨Hx, %rx⟩
    let tmp := zs.take xs.length ++ List.replicate (zs.length - xs.length) (W64 0)
    have lt : tmp.length = zs.length := by simp [tmp]; omega
    have hp : resizedInput d s n = none →
        x = slice.slice z w64 (W64 0) x.len ∧ xs = tmp.take xs.length := by
      intro hd
      refine ⟨resized_prefix _ _ _ _ _ _ _ ax (fun h => (hr.2 h).1) hd, ?_⟩
      unfold tmp
      rw [List.take_left' (by rw [List.length_take]; omega)]
      exact (rx hd).2
    rw [List.length_drop, lx, hzero]
    wp_apply wp_copy_operand z x tmp xs _ hx.1 (by omega) hp $$ [$Hz $Hx] as %cnt ⟨Hz, Hx⟩
    ihave Hx := operand_restore d s x n xs $$ Hx
    have ht : tmp.drop xs.length = List.replicate (zs.length - xs.length) (W64 0) := by
      unfold tmp
      rw [List.drop_left' (by rw [List.length_take]; omega)]
    rw [ht]
    let vs := xs ++ List.replicate (zs.length - xs.length) (W64 0)
    have hv : vs.length = i.toNat / 64 + 1 := by simp [vs]; omega
    have hvn : natNormalized vs ∨ vs.length = i.toNat / 64 + 1 := .inr hv
    have hvv : natValue vs = natValue xs := natValue_pad _ _
  all_goals
    try
      wp_method_call
      wp_auto
      wp_apply wp_make s ws x.len (by omega) (.inr (by omega)) s rfl rfl $$ [$Hs $Hc]
        as %z ⟨%zs, Hz, Hzc, Ho, -, %hr⟩
      ihave %lz := ownSlice_len $$ Hz
      have lm : zs.length = xs.length := by rw [lz.1, hr.1, lx]
      icases split_old_words s ws x.len $$ Ho with ⟨Ho, -⟩
      icases operand_resize s x z ws xs zs d x.len ax (by omega) hr.2 $$ [$Hx $Ho] with ⟨Hx, %rx⟩
      have hp : resizedInput d s x.len = none →
          x = slice.slice z w64 (W64 0) x.len ∧ xs = zs.take xs.length := by
        intro hd
        exact ⟨resized_prefix _ _ _ _ _ _ _ ax (fun h => (hr.2 h).1) hd, (rx hd).2⟩
      wp_apply wp_copy_operand z x zs xs _ hx.1 (by omega) hp $$ [$Hz $Hx] as %cnt ⟨Hz, Hx⟩
      ihave Hx := operand_restore d s x x.len xs $$ Hx
      rw [List.drop_of_length_le (Nat.le_of_eq lm), List.append_nil]
      let vs := xs
      have hvn : natNormalized vs ∨ vs.length = i.toNat / 64 + 1 := .inl nx
      have hvv : natValue vs = natValue xs := rfl
  rotate_right
  focus
    wp_if_destruct
    · iapply HΦ
      iexists xs
      iframe
      ipureintro
      refine ⟨nx, clear_above xs i.toNat ?_⟩
      rw [← hj']
      unfold j
      word
  all_goals
    ihave %lz' := ownSlice_len z _ vs $$ Hz
    have hidx : 0 ≤ sint.Z j ∧ sint.Z j < sint.Z z.len := by
      rw [hr.1]
      first | (unfold n; word) | (unfold j; word)
    have hvj : i.toNat / 64 < vs.length := by rw [← hj', lz'.1]; word
    let w := vs[i.toNat / 64]
    rw [ite_eq_left hidx]
    wp_auto
    rw [ite_eq_left hidx]
    wp_apply wp_load_slice_index z (sint.Z j) vs _ w hidx.1 $$ [Hz] as Hz
    · iframe; ipureintro
      change vs[sint.nat j]? = some w
      rw [hj']
      exact List.getElem?_eq_getElem hvj
    wp_auto
  · let v := w &&& ~~~(W64 1 <<< k)
    wp_apply wp_store_slice_index z (sint.Z j) vs v $$ [Hz] as Hz
    · iframe; ipureintro; word
    wp_method_call
    wp_auto
    wp_apply math.big.wp_norm_owned wp_norm z _ $$ [$Hz $Hzc] as %r ⟨%rs, Hr, Hrc, %hn⟩
    iapply HΦ
    iexists rs
    iframe
    ipureintro
    refine ⟨hn.2.2.1, ?_⟩
    rw [hn.2.2.2, show (sint.Z j).toNat = i.toNat / 64 from hj']
    apply writesBit_store vs _ v _ hvj
    intro n hn
    rw [← hk]
    exact word_clear_bit w k n hn
  all_goals
    let v := w ||| (W64 1 <<< k)
    wp_apply wp_store_slice_index z (sint.Z j) vs v $$ [Hz] as Hz
    · iframe; ipureintro; word
    iapply HΦ
    iexists vs.set (sint.nat j) v
    iframe
    ipureintro
    rw [hj', he, ← hvv]
    refine ⟨normalized_set_bit vs _ k (by omega) hvj hvn, ?_⟩
    apply writesBit_store vs _ v _ hvj
    intro m hm
    rw [← hk]
    exact word_set_bit w k m hm

end proof

end Perennial
