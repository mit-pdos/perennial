/-
The proof of `math/big.nat.add`.
-/
module

public import Perennial.Spec.math.big.nat__add
public import Perennial.Spec.math.big.nat__set
public import Perennial.Proof.math.big.Make
public import Perennial.Spec.math.big.addVV
public import Perennial.Spec.math.big.addVW
public import Perennial.Proof.math.big.Normalize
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

theorem math.big.nat.add.wp_proof
    (wp_set : math.big.nat.set.spec (GF := GF) (hG := hG))
    (wp_make : math.big.nat.make.spec (GF := GF) (hG := hG))
    (wp_addVV : math.big.addVV.spec (GF := GF) (hG := hG))
    (wp_addVW : math.big.addVW.spec (GF := GF) (hG := hG))
    (wp_norm : math.big.nat.norm.spec (GF := GF) (hG := hG)) :
    math.big.nat.add.spec (GF := GF) (hG := hG) := by
  -- The only recursive call swaps the arguments so the longer input comes first.
  suffices ordered : ∀ (s x y : GoSlice) (ws xs ys : List w64) (dx dy : Option DFrac),
      sameInput dx s x ws xs → sameInput dy s y ws ys →
      natNormalized xs → natNormalized ys → ¬sint.Z x.len < sint.Z y.len →
      ∀ recv : GoSlice, recv.ptr = s.ptr → recv.cap = s.cap →
      {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ s ↦* ws ∗ ownSliceCap w64 s (DFrac.own 1) ∗
          operand dx x xs ∗ operand dy y ys }}
        (App (App (Val (recv @!! nat.ty @!! go!"add")) (Val #x)) (Val #y))
      {{ (r : GoSlice), RET #r; ∃ vs : List w64,
          r ↦* vs ∗ ownSliceCap w64 r (DFrac.own 1) ∗ backing s r ∗ operand dx x xs ∗ operand dy y ys ∗
          ⌜natNormalized vs ∧ natValue vs = natValue xs + natValue ys⌝ }} by
    intro s x y ws xs ys dx dy ax ay nx ny recv hp hc
    by_cases hm : sint.Z x.len < sint.Z y.len
    · wp_start as ⟨Hs, Hc, Hx, Hy⟩
      wp_auto
      rw [decide_eq_true hm]
      wp_auto
      wp_method_call
      wp_auto
      wp_apply ordered s y x ws ys xs dy dx ay ax ny nx (by omega) recv hp hc $$ [$Hs $Hc $Hy $Hx]
        as %r ⟨%vs, Hr, Hrc, Hback, Hy, Hx, %hn⟩
      iapply HΦ
      iexists vs
      iframe
      ipureintro
      rw [Int.add_comm]
      exact hn
    exact ordered s x y ws xs ys dx dy ax ay nx ny hm recv hp hc
  have wp_make := math.big.wp_make_owned wp_make
  intro s x y ws xs ys dx dy ax ay nx ny hm recv hp hc
  wp_start as ⟨Hs, Hc, Hx, Hy⟩
  ihave %hx := operand_info s x ws xs dx ax $$ [$Hs $Hx]
  ihave %hy := operand_info s y ws ys dy ay $$ [$Hs $Hy]
  ihave %hs := ownSlice_wf $$ Hs
  have hl : ys.length ≤ xs.length := by omega
  wp_auto
  rw [decide_eq_false hm]
  wp_auto
  by_cases ex : x.len = W64 0
  · rw [decide_eq_true ex]
    wp_auto
    rw [ite_eq_left (by word)]
    rw [show slice.slice recv w64 (W64 0) (W64 0) = slice.slice s w64 (W64 0) (W64 0) by
      unfold slice.slice sliceIndexRef; rw [hp, hc]]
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
    wp_apply wp_set s ws x xs dx ax recv hp hc $$ [$Hs $Hc $Hx] as %r ⟨Hr, Hrc, Hback, Hx⟩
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
  let m := sint.nat x.len
  let k := x.len + W64 1
  have hk : sint.nat k = m + 1 := by unfold k m; word
  wp_apply wp_make s ws k (by unfold k; word) (.inr (by unfold k; word)) recv hp hc $$ [$Hs $Hc]
    as %z ⟨%vs, Hz, Hzc, Ho, Hoc, %hr⟩
  ihave Hoc : (oldCap s k : IProp GF) $$ [Hoc]
  · unfold oldCap; iexact Hoc
  ihave %hz := ownSlice_wf $$ Hz
  ihave %lv := ownSlice_len $$ Hz
  have lx : xs.length = m := by unfold m; word
  have ly : ys.length = sint.nat y.len := by word
  have lm : vs.length = m + 1 := by rw [lv.1, hr.1, hk]
  have hpos : 0 < sint.nat y.len := by word
  have bm : 0 ≤ sint.Z x.len ∧ sint.Z x.len ≤ sint.Z z.len := by rw [hr.1]; unfold k; word
  have bx : 0 ≤ sint.Z y.len ∧ sint.Z y.len ≤ sint.Z x.len := by omega
  icases split_old_words s ws k $$ Ho with ⟨Ho₁, Ho₂⟩
  icases borrow_operand s x z ws xs vs dx k ax (by omega) hr.2 $$ [$Hx $Ho₁]
    with ⟨Hx, HreturnX, %rx⟩
  icases borrow_operand s y z ws ys vs dy k ay (by omega) hr.2 $$ [$Hy $Ho₂]
    with ⟨Hy, HreturnY, %ry⟩
  let zs := vs.take m
  have le : zs.length = xs.length := by unfold zs; rw [List.length_take]; omega
  have hxs (hd : resizedInput dx s k = none) : xs = zs := by
    have h := (rx hd).2
    rw [lx] at h
    exact h
  icases (ownSlice_split_all x.len z _ vs bm).1 $$ Hz with ⟨Hz, Htop⟩
  icases (ownSlice_split y.len z _ zs (W64 0) x.len ⟨by decide, by word, bx.2⟩).1 $$ Hz
    with ⟨Hz₁, Hz₂⟩
  rw [show sint.nat y.len - sint.nat (W64 0) = sint.nat y.len by word]
  icases (operand_split _ x xs y.len bx).1 $$ Hx with ⟨Hx₁, Hx₂⟩
  let zl := slice.slice z w64 (W64 0) y.len
  let xl := slice.slice x w64 (W64 0) y.len
  let n := sint.nat y.len
  have lz₁ : (zs.take n).length = n := by rw [List.length_take]; unfold n; omega
  have lx₁ : (xs.take n).length = n := by rw [List.length_take]; unfold n; omega
  have ax₁ : resizedInput dx s k = none → xl.ptr = zl.ptr ∧ xs.take n = zs.take n := by
    intro hd
    have hp := (rx hd).1
    refine ⟨by unfold xl zl slice.slice sliceIndexRef; rw [hp], ?_⟩
    have hv := hxs hd
    rw [hv]
  have ay₁ : resizedInput dy s k = none → y.ptr = zl.ptr ∧ ys = zs.take n := by
    intro hd
    obtain ⟨hp, hv⟩ := ry hd
    refine ⟨?_, by rw [ly] at hv; unfold zs; rw [List.take_take, Nat.min_eq_left (by unfold n; omega)]; exact hv⟩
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
  wp_apply wp_addVV zl xl y _ _ _ _ _ rfl (slice_prefix_len z y.len).1.symm axl ayl
    $$ [$Hz₁ $Hx₁ $Hy] as %c ⟨%lo, Hlo, Hx₁, Hy, %hc⟩
  ihave Hx₁ := Hrx $$ Hx₁
  ihave Hy := Hry $$ Hy
  icases HreturnY $$ Hy with ⟨Hy, Hoy⟩
  ihave %hlo := ownSlice_len $$ Hlo
  have llo : lo.length = n := by rw [hlo.1, show zl.len = y.len from (slice_prefix_len z y.len).1]
  have low := hc.2
  rw [lz₁] at low
  have htop : (vs.drop m).length = 1 := by rw [List.length_drop, lm]; omega
  obtain ⟨w, hw⟩ := List.length_eq_one_iff.mp htop
  have hidx : 0 ≤ sint.Z x.len ∧ sint.Z x.len < sint.Z z.len := by rw [hr.1]; unfold k; word
  wp_if_destruct
  · rw [ite_eq_left (by word)]
    wp_auto
    rw [ite_eq_left (by word)]
    wp_auto
    let zh := slice.slice z w64 y.len x.len
    let xh := slice.slice x w64 y.len x.len
    have ah : resizedInput dx s k = none → xh.ptr = zh.ptr ∧ xs.drop n = zs.drop n := by
      intro hd
      have hp := (rx hd).1
      refine ⟨by unfold xh zh slice.slice sliceIndexRef; rw [hp], ?_⟩
      have hv := hxs hd
      rw [hv]
    have hzh : 0 < (zs.drop n).length := by rw [List.length_drop]; unfold n; omega
    icases operand_vector zh xh (zs.drop n) (xs.drop n) _ hzh (by simp [le]) ah
      $$ [$Hz₂ $Hx₂] with ⟨Hz₂, Hx₂, Hrh, %axh⟩
    have hlen : xh.len = zh.len := rfl
    wp_apply wp_addVW zh xh c _ _ _ hlen axh $$ [$Hz₂ $Hx₂] as %f ⟨%hi, Hhi, Hx₂, %hf⟩
    ihave Hx₂ := Hrh $$ Hx₂
    ihave %lhi := ownSlice_len $$ Hhi
    have lhi' : hi.length = (zs.drop n).length := by
      rw [lhi.1, List.length_drop, le, lx]
      unfold zh n m slice.slice
      word
    have high := hf.2
    rw [← lhi'] at high
    have hj := add_join xs ys lo hi n c f (by unfold n; omega) llo low high
    have lsum : (lo ++ hi).length = m := by
      rw [List.length_append, lhi', List.length_drop]; unfold n at *; omega
    ihave Hz := ownSlice_combine y.len z _ lo hi (W64 0) x.len
      ⟨by rw [llo]; unfold n; word, by decide, by word, bx.2⟩ $$ Hlo Hhi
    ihave Hz := combine_words z x.len _ _ lsum bm $$ [$Hz $Htop]
    ihave Hx := (operand_split _ x xs y.len bx).2 $$ [$Hx₁ $Hx₂]
    icases HreturnX $$ Hx with ⟨Hx, Hox⟩
    rw [ite_eq_left hidx]
    wp_apply wp_store_slice_index z (sint.Z x.len) _ f $$ [Hz] as Hz
    · iframe; ipureintro; rw [List.length_append, List.length_drop]; unfold m at *; omega
    have hset : ((lo ++ hi) ++ vs.drop m).set m f = (lo ++ hi) ++ [f] := by
      rw [hw, List.set_append_right _ _ (Nat.le_of_eq lsum), lsum, Nat.sub_self]; rfl
    rw [hset]
    wp_method_call
    wp_auto
    wp_apply math.big.wp_norm_owned wp_norm z _ $$ [$Hz $Hzc] as %r ⟨%rs, Hr, Hrc, %hn⟩
    ihave Hback := backing.normalize s z r ws k (fun h => (hr.2 h).1) hn.1 $$ [$Hox $Hoy $Hoc]
    iapply HΦ
    iexists rs
    iframe
    ipureintro
    exact ⟨hn.2.2.1, hn.2.2.2.trans hj⟩
  · have heq : y.len = x.len := by word
    have ln : n = m := by unfold n m; rw [heq]
    have hj : natValue (lo ++ [c]) = natValue xs + natValue ys := by
      rw [natValue_snoc, llo]
      rw [List.take_of_length_le (by omega)] at low
      exact low
    ihave Hx := (operand_split _ x xs y.len bx).2 $$ [$Hx₁ $Hx₂]
    icases HreturnX $$ Hx with ⟨Hx, Hox⟩
    have ez : zl = slice.slice z w64 (W64 0) x.len := by unfold zl; rw [heq]
    rw [ez, ite_eq_left hidx]
    ihave Hz := combine_words z x.len lo (vs.drop m) (llo.trans ln) bm $$ [$Hlo $Htop]
    wp_apply wp_store_slice_index z (sint.Z x.len) _ c $$ [Hz] as Hz
    · iframe; ipureintro; rw [List.length_append, List.length_drop]; unfold m at *; omega
    have hset : (lo ++ vs.drop m).set m c = lo ++ [c] := by
      rw [hw, List.set_append_right _ _ (Nat.le_of_eq (llo.trans ln)), llo, ln, Nat.sub_self]; rfl
    rw [hset]
    wp_method_call
    wp_auto
    wp_apply math.big.wp_norm_owned wp_norm z _ $$ [$Hz $Hzc] as %r ⟨%rs, Hr, Hrc, %hn⟩
    ihave Hback := backing.normalize s z r ws k (fun h => (hr.2 h).1) hn.1 $$ [$Hox $Hoy $Hoc]
    iapply HΦ
    iexists rs
    iframe
    ipureintro
    exact ⟨hn.2.2.1, hn.2.2.2.trans hj⟩

end proof

end Perennial
