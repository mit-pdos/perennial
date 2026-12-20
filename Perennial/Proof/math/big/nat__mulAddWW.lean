/-
The proof of `math/big.nat.mulAddWW`.
-/
module

public import Perennial.Spec.math.big.nat__mulAddWW
public import Perennial.Spec.math.big.nat__setWord
public import Perennial.Proof.math.big.Make
public import Perennial.Spec.math.big.mulAddVWW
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

theorem math.big.nat.mulAddWW.wp_proof
    (wp_setWord : math.big.nat.setWord.spec (GF := GF) (hG := hG))
    (wp_make : math.big.nat.make.spec (GF := GF) (hG := hG))
    (wp_mulAddVWW : math.big.mulAddVWW.spec (GF := GF) (hG := hG))
    (wp_norm : math.big.nat.norm.spec (GF := GF) (hG := hG)) :
    math.big.nat.mulAddWW.spec (GF := GF) (hG := hG) := fun s x ws xs d y a ha => by
  have wp_make := math.big.wp_make_owned wp_make
  wp_start as ⟨Hs, Hc, Hx⟩
  ihave %hx := operand_info s x ws xs d ha $$ [$Hs $Hx]
  wp_auto
  wp_if_destruct
  focus
    have he : xs = [] := List.eq_nil_of_length_eq_zero (by word)
    have hzero : natValue xs * uint.Z y = 0 := by simp [he, natValue]
  rotate_left
  focus
    wp_if_destruct
    focus
      have hzero : natValue xs * uint.Z (W64 0) = 0 := by simp [uint.Z]
  rotate_left
  focus
    wp_method_call
    wp_auto
    unfold maxAddr at hx
    let k := x.len + W64 1
    let m := sint.nat x.len
    have hk : sint.nat k = m + 1 := by unfold k m; word
    wp_apply wp_make s ws k (by unfold k; word) (.inr (by unfold k; word)) s rfl rfl $$ [$Hs $Hc]
      as %z ⟨%vs, Hz, Hzc, Ho, Hoc, %hr⟩
    ihave %hz := ownSlice_wf $$ Hz
    ihave %lv := ownSlice_len $$ Hz
    have lx : xs.length = m := by unfold m; word
    have lm : vs.length = m + 1 := by rw [lv.1, hr.1, hk]
    have bm : 0 ≤ sint.Z x.len ∧ sint.Z x.len < sint.Z z.len := by rw [hr.1]; unfold k; word
    icases split_old_words s ws k $$ Ho with ⟨Ho, Hother⟩
    icases math.big.borrow_operand s x z ws xs vs d k ha (by omega) hr.2 $$ [$Hx $Ho] with ⟨Hx, Hreturn, %rx⟩
    let zs := vs.take m
    let zl := slice.slice z w64 (W64 0) x.len
    have le : zs.length = xs.length := by unfold zs; rw [List.length_take]; omega
    have ax : resizedInput d s k = none → x.ptr = zl.ptr ∧ xs = zs := by
      intro hd
      obtain ⟨hp, he⟩ := rx hd
      rw [lx] at he
      refine ⟨?_, he⟩
      simp only [zl, slice.slice, sliceIndexRef, show sint.Z (W64 0) = 0 from rfl,
        go.arrayIndexRef_0, hp]
    icases (ownSlice_split_all x.len z _ vs ⟨bm.1, by omega⟩).1 $$ Hz with ⟨Hz, Htop⟩
    icases operand_vector zl x zs xs _ (by rw [le, lx]; unfold m; word) le.symm ax
      $$ [$Hz $Hx] with ⟨Hz, Hx, Hback, %hax⟩
    rw [ite_eq_left (show 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z x.len ∧ sint.Z x.len ≤ sint.Z z.cap by word)]
    wp_auto
    wp_apply wp_mulAddVWW zl x zs xs _ y a (slice_prefix_len _ _).1.symm hax $$ [$Hz $Hx]
      as %c ⟨%rs, Hz, Hx, %hv⟩
    rw [ite_eq_left bm]
    ihave Hx := Hback $$ Hx
    icases Hreturn $$ Hx with ⟨Hx, Ho⟩
    ihave %lr := ownSlice_len $$ Hz
    have he : rs.length = m := by rw [lr.1]; unfold zl; rw [(slice_prefix_len _ _).1]
    ihave Hz := combine_words z x.len rs _ he ⟨bm.1, by omega⟩ $$ [$Hz $Htop]
    wp_apply wp_store_slice_index z (sint.Z x.len) _ c $$ [Hz] as Hz
    · iframe; ipureintro; rw [List.length_append, List.length_drop, he]; unfold m at *; word
    obtain ⟨w, hw⟩ := List.length_eq_one_iff.mp
      (show (vs.drop m).length = 1 by rw [List.length_drop]; omega)
    rw [hw, List.set_append_right _ _ (Nat.le_of_eq he), he, Nat.sub_self, show [w].set 0 c = [c] from rfl]
    wp_method_call
    wp_auto
    wp_apply math.big.wp_norm_owned wp_norm z (rs ++ [c]) $$ [$Hz $Hzc] as %r ⟨%us, Hr, Hrc, %hu⟩
    ihave Hother : math.big.oldHalf s ws k $$ [Hother]
    · unfold math.big.oldHalf; iexact Hother
    ihave Hoc : math.big.oldCap s k $$ [Hoc]
    · unfold math.big.oldCap; iexact Hoc
    ihave Hb := math.big.backing.normalize s z r ws k (fun h => (hr.2 h).1) hu.1 $$ [$Ho $Hother $Hoc]
    iapply HΦ
    iexists us
    iframe
    ipureintro
    refine ⟨hu.2.2.1, hu.2.2.2.trans ?_⟩
    rw [natValue_snoc, he, ← lx, ← le]
    exact hv
  all_goals
    wp_method_call
    wp_auto
    wp_apply wp_setWord s ws a $$ [$Hs $Hc] as %r ⟨Hr, Hrc, Hb⟩
    iapply HΦ
    iexists _
    iframe
    ipureintro
    rw [hzero]
    split
    · subst a; exact ⟨by unfold natNormalized; decide, rfl⟩
    rename_i h
    simp [natNormalized, natValue]; exact h

end proof

end Perennial
