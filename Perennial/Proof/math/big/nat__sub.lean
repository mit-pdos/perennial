/-
The proof of `math/big.nat.sub`.
-/
module

public import Perennial.Spec.math.big.nat__sub
public import Perennial.Spec.math.big.nat__set
public import Perennial.Proof.math.big.Make
public import Perennial.Spec.math.big.subVV
public import Perennial.Spec.math.big.subVW
public import Perennial.Proof.math.big.Normalize
public import Perennial.Proof.math.big.Compare
public import Perennial.Proof.math.big.Carry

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

theorem math.big.nat.sub.wp_proof
    (wp_set : math.big.nat.set.spec (GF := GF) (hG := hG))
    (wp_make : math.big.nat.make.spec (GF := GF) (hG := hG))
    (wp_subVV : math.big.subVV.spec (GF := GF) (hG := hG))
    (wp_subVW : math.big.subVW.spec (GF := GF) (hG := hG))
    (wp_norm : math.big.nat.norm.spec (GF := GF) (hG := hG)) :
    math.big.nat.sub.spec (GF := GF) (hG := hG) := fun s x y ws xs ys dx dy ax ay nx ny hle => by
  have wp_make := math.big.wp_make_owned wp_make
  wp_start as ⟨Hs, Hc, Hx, Hy⟩
  ihave %hx := operand_info s x ws xs dx ax $$ [$Hs $Hx]
  ihave %hy := operand_info s y ws ys dy ay $$ [$Hs $Hy]
  ihave %hs := ownSlice_wf $$ Hs
  have hl : ys.length ≤ xs.length := by
    apply Nat.le_of_not_lt; intro h
    exact (Int.not_lt.mpr hle) (natValue_lt_of_length_lt xs ys ny (by omega))
  have hm : ¬sint.Z x.len < sint.Z y.len := by omega
  wp_auto
  rw [decide_eq_false hm]
  wp_auto
  by_cases ex : x.len = W64 0
  · rw [decide_eq_true ex]
    wp_auto
    rw [ite_eq_left (by word)]
    wp_auto
    icases ownSlice_slice_with_cap (W64 0) (W64 0) s ws ⟨by decide, by decide, hs.1⟩
      $$ [$Hs $Hc] with ⟨-, Hr, Hrc⟩
    simp only [subslice, show sint.nat (W64 0) = 0 from rfl, List.take_zero, List.drop_zero]
    iapply HΦ
    iexists []
    iframe
    isplit
    · unfold backing; ileft; ipureintro; rw [(slice_prefix_len _ _).1]
    ipureintro
    have hx0 : xs = [] := List.eq_nil_of_length_eq_zero (by word)
    have hy0 : ys = [] := by simpa [hx0] using hl
    simp [hx0, hy0, natNormalized, natValue]
  rw [decide_eq_false ex]
  wp_auto
  by_cases ey : y.len = W64 0
  · rw [decide_eq_true ey]
    wp_auto
    wp_method_call
    wp_auto
    wp_apply wp_set s ws x xs dx ax s rfl rfl $$ [$Hs $Hc $Hx] as %r ⟨Hr, Hrc, Hback, Hx⟩
    iapply HΦ
    iexists xs
    iframe
    ipureintro
    have hy0 : ys = [] := List.eq_nil_of_length_eq_zero (by word)
    exact ⟨nx, by simp [hy0, natValue]⟩
  rw [decide_eq_false ey]
  wp_auto
  wp_method_call
  wp_auto
  have hb := hx.2.2
  unfold maxAddr at hb
  wp_apply wp_make s ws x.len (by omega) (.inr (by omega)) s rfl rfl $$ [$Hs $Hc]
    as %z ⟨%zs, Hz, Hzc, Ho, Hoc, %hr⟩
  ihave Hoc : (oldCap s x.len : IProp GF) $$ [Hoc]
  · unfold oldCap; iexact Hoc
  ihave %hz := ownSlice_wf $$ Hz
  ihave %lz := ownSlice_len $$ Hz
  have lx : xs.length = sint.nat x.len := by word
  have ly : ys.length = sint.nat y.len := by word
  have le : zs.length = xs.length := by rw [lz.1, hr.1, lx]
  have hpos : 0 < sint.nat y.len := by word
  have bz : 0 ≤ sint.Z y.len ∧ sint.Z y.len ≤ sint.Z z.len := by rw [hr.1]; omega
  have bx : 0 ≤ sint.Z y.len ∧ sint.Z y.len ≤ sint.Z x.len := by omega
  icases split_old_words s ws x.len $$ Ho with ⟨Ho₁, Ho₂⟩
  icases borrow_operand s x z ws xs zs dx x.len ax (by omega) hr.2 $$ [$Hx $Ho₁]
    with ⟨Hx, HreturnX, %rx⟩
  icases borrow_operand s y z ws ys zs dy x.len ay (by omega) hr.2 $$ [$Hy $Ho₂]
    with ⟨Hy, HreturnY, %ry⟩
  icases (ownSlice_split_all y.len z _ zs bz).1 $$ Hz with ⟨Hz₁, Hz₂⟩
  icases (operand_split _ x xs y.len bx).1 $$ Hx with ⟨Hx₁, Hx₂⟩
  let zl := slice.slice z w64 (W64 0) y.len
  let xl := slice.slice x w64 (W64 0) y.len
  let n := sint.nat y.len
  have lz₁ : (zs.take n).length = n := by rw [List.length_take]; unfold n; omega
  have lx₁ : (xs.take n).length = n := by rw [List.length_take]; unfold n; omega
  have ax₁ : resizedInput dx s x.len = none → xl.ptr = zl.ptr ∧ xs.take n = zs.take n := by
    intro hd
    obtain ⟨hp, hv⟩ := rx hd
    refine ⟨by unfold xl zl slice.slice sliceIndexRef; rw [hp], ?_⟩
    rw [← le, List.take_length] at hv
    rw [hv]
  have ay₁ : resizedInput dy s x.len = none → y.ptr = zl.ptr ∧ ys = zs.take n := by
    intro hd
    obtain ⟨hp, hv⟩ := ry hd
    refine ⟨?_, by rw [ly] at hv; exact hv⟩
    simp only [zl, slice.slice, sliceIndexRef, show sint.Z (W64 0) = 0 from rfl, go.arrayIndexRef_0, hp]
  icases operand_vector zl xl (zs.take n) (xs.take n) _ (by omega) (by omega) ax₁
    $$ [$Hz₁ $Hx₁] with ⟨Hz₁, Hx₁, Hrx, %axl⟩
  icases operand_vector zl y (zs.take n) ys _ (by omega) (by unfold n at *; omega) ay₁
    $$ [$Hz₁ $Hy] with ⟨Hz₁, Hy, Hry, %ayl⟩
  rw [ite_eq_left (by word)]
  wp_auto
  rw [ite_eq_left (by word)]
  wp_auto
  rw [ite_eq_left (by word)]
  rw [← slice_slice_trivial (V := w64) y]
  wp_apply wp_subVV zl xl y _ _ _ _ _ rfl (slice_prefix_len z y.len).1.symm axl ayl
    $$ [$Hz₁ $Hx₁ $Hy] as %c ⟨%lo, Hlo, Hx₁, Hy, %hc⟩
  ihave Hx₁ := Hrx $$ Hx₁
  ihave Hy := Hry $$ Hy
  icases HreturnY $$ Hy with ⟨Hy, Hoy⟩
  ihave %hlo := ownSlice_len $$ Hlo
  have llo : lo.length = n := by rw [hlo.1, show zl.len = y.len from (slice_prefix_len z y.len).1]
  have low := hc.2
  rw [lz₁] at low
  wp_if_destruct
  · rw [ite_eq_left (by word)]
    wp_auto
    rw [ite_eq_left (by word)]
    wp_auto
    let zh := slice.slice z w64 y.len z.len
    let xh := slice.slice x w64 y.len x.len
    have ah : resizedInput dx s x.len = none → xh.ptr = zh.ptr ∧ xs.drop n = zs.drop n := by
      intro hd
      obtain ⟨hp, hv⟩ := rx hd
      refine ⟨by unfold xh zh slice.slice sliceIndexRef; rw [hp], ?_⟩
      rw [← le, List.take_length] at hv
      rw [hv]
    have hzh : 0 < (zs.drop n).length := by rw [List.length_drop]; unfold n; omega
    icases operand_vector zh xh (zs.drop n) (xs.drop n) _ hzh (by simp [le]) ah
      $$ [$Hz₂ $Hx₂] with ⟨Hz₂, Hx₂, Hrh, %axh⟩
    have hlen : xh.len = zh.len := by unfold xh zh slice.slice; rw [hr.1]
    wp_apply wp_subVW zh xh c _ _ _ hlen axh $$ [$Hz₂ $Hx₂] as %f ⟨%hi, Hhi, Hx₂, %hf⟩
    ihave Hx₂ := Hrh $$ Hx₂
    ihave %lhi := ownSlice_len $$ Hhi
    have lhi' : hi.length = (zs.drop n).length := by
      rw [lhi.1, List.length_drop, lz.1]
      unfold zh n slice.slice
      word
    have high := hf.2
    rw [← lhi'] at high
    have hj := sub_join xs ys lo hi n c f (by unfold n; omega) llo low high
    obtain ⟨he, hv⟩ := no_borrow _ _ _ (Int.sub_nonneg.mpr hle) hj
    ihave Hz := combine_words z y.len lo hi llo bz $$ [$Hlo $Hhi]
    ihave Hx := (operand_split _ x xs y.len bx).2 $$ [$Hx₁ $Hx₂]
    icases HreturnX $$ Hx with ⟨Hx, Hox⟩
    rw [decide_eq_true he]
    wp_auto
    wp_method_call
    wp_auto
    wp_apply math.big.wp_norm_owned wp_norm z _ $$ [$Hz $Hzc] as %r ⟨%vs, Hr, Hrc, %hn⟩
    ihave Hback := backing.normalize s z r ws x.len (fun h => (hr.2 h).1) hn.1 $$ [$Hox $Hoy $Hoc]
    iapply HΦ
    iexists vs
    iframe
    ipureintro
    exact ⟨hn.2.2.1, hn.2.2.2.trans hv⟩
  · have heq : y.len = x.len := by word
    have ln : n = xs.length := by unfold n; rw [heq, lx]
    rw [← llo] at low
    rw [llo, ln, List.take_length] at low
    rw [← ln, ← llo] at low
    obtain ⟨he, hv⟩ := no_borrow _ _ _ (Int.sub_nonneg.mpr hle) low
    ihave Hx := (operand_split _ x xs y.len bx).2 $$ [$Hx₁ $Hx₂]
    icases HreturnX $$ Hx with ⟨Hx, Hox⟩
    have ez : zl = z := by unfold zl; rw [heq, ← hr.1, ← slice_slice_trivial (V := w64)]
    rw [ez, decide_eq_true he]
    wp_auto
    wp_method_call
    wp_auto
    wp_apply math.big.wp_norm_owned wp_norm z _ $$ [$Hlo $Hzc] as %r ⟨%vs, Hr, Hrc, %hn⟩
    ihave Hback := backing.normalize s z r ws x.len (fun h => (hr.2 h).1) hn.1 $$ [$Hox $Hoy $Hoc]
    iapply HΦ
    iexists vs
    iframe
    ipureintro
    exact ⟨hn.2.2.1, hn.2.2.2.trans hv⟩

end proof

end Perennial
