/-
Subtraction into a reusable scratch region for Karatsuba. The return
slice keeps its backing array, even for a zero operand or cancellation.
-/
module

public import Perennial.Proof.math.big.FixedProduct
public import Perennial.Spec.math.big.subVV
public import Perennial.Spec.math.big.subVW
public import Perennial.Proof.math.big.Normalize
public import Perennial.Proof.math.big.Compare
public import Perennial.Proof.math.big.Carry

@[expose] public section

noncomputable section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : math.big.Assumptions]

theorem wp_set_fixed (wp_make : nat.make.spec (GF := GF) (hG := hG))
    (s z x : GoSlice) (zs xs : List w64) (dx : DFrac)
    (hs : z = slice.slice s w64 (W64 0) z.len) (hl : zs.length = xs.length) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ z ↦* zs ∗ x ↦*{dx} xs }}
      (App (Val (s @!! nat.ty @!! go!"set")) (Val #x))
    {{ RET #z; z ↦* xs ∗ x ↦*{dx} xs }} := by
  wp_start as ⟨Hz, Hx⟩
  ihave %lx := ownSlice_len $$ Hx
  ihave %lz := ownSlice_len $$ Hz
  ihave %wz := ownSlice_wf $$ Hz
  have hc : z.cap = s.cap := by rw [hs, (slice_prefix_len _ _).2]
  rw [hc] at wz
  have he : x.len = z.len := by word
  wp_auto
  wp_method_call
  wp_auto
  rw [he]
  wp_apply wp_make s z.len wz.1 (.inl wz.2) as %a Ha
  rw [ite_eq_left wz.2]
  icases Ha with %ha
  rw [← hs] at ha
  subst a
  wp_apply wp_slice_copy z zs x xs dx $$ [$Hz $Hx] as %n ⟨-, Hz, Hx⟩
  simp only [hl, List.take_length, List.drop_of_length_le (Nat.le_of_eq hl), List.append_nil]
  iapply HΦ
  iframe

set_option maxHeartbeats 1300000 in
theorem wp_sub_fixed
    (wp_make : nat.make.spec (GF := GF) (hG := hG))
    (wp_subVV : subVV.spec (GF := GF) (hG := hG))
    (wp_subVW : subVW.spec (GF := GF) (hG := hG))
    (wp_norm : nat.norm.spec (GF := GF) (hG := hG))
    (s z x y : GoSlice) (zs xs ys : List w64) (dx dy : DFrac)
    (hs : z = slice.slice s w64 (W64 0) z.len)
    (le : zs.length = xs.length) (nx : natNormalized xs) (ny : natNormalized ys)
    (hle : natValue ys ≤ natValue xs) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ z ↦* zs ∗ x ↦*{dx} xs ∗ y ↦*{dy} ys }}
      (App (App (Val (s @!! nat.ty @!! go!"sub")) (Val #x)) (Val #y))
    {{ (r : GoSlice), RET #r; ∃ rs : List w64, z ↦* rs ∗ x ↦*{dx} xs ∗ y ↦*{dy} ys ∗
      ⌜FixedResult (GF := GF) (hG := hG) z r zs rs (natValue xs - natValue ys)⌝ }} := by
  wp_start as ⟨Hz, Hx, Hy⟩
  ihave %hx := ownSlice_len $$ Hx
  ihave %hy := ownSlice_len $$ Hy
  ihave %lz := ownSlice_len $$ Hz
  ihave %wz := ownSlice_wf $$ Hz
  ihave %wx := ownSlice_wf $$ Hx
  ihave %wy := ownSlice_wf $$ Hy
  have hc : z.cap = s.cap := by rw [hs, (slice_prefix_len _ _).2]
  have hr : z.len = x.len := by word
  have hl : ys.length ≤ xs.length := by
    apply Nat.le_of_not_lt; intro h
    exact (Int.not_lt.mpr hle) (natValue_lt_of_length_lt xs ys ny (by word))
  have hm : ¬sint.Z x.len < sint.Z y.len := by word
  wp_auto
  rw [decide_eq_false hm]
  wp_auto
  by_cases ex : x.len = W64 0
  · rw [decide_eq_true ex]
    wp_auto
    rw [ite_eq_left (by word)]
    wp_auto
    iapply HΦ
    iexists zs
    iframe
    ipureintro
    have hx0 : xs = [] := List.eq_nil_of_length_eq_zero (by word)
    have hy0 : ys = [] := by simpa [hx0] using hl
    rw [hx0, hy0, Int.sub_self]
    exact FixedResult.empty _ _ _ hs wz.1
  rw [decide_eq_false ex]
  wp_auto
  by_cases ey : y.len = W64 0
  · rw [decide_eq_true ey]
    wp_auto
    wp_method_call
    wp_auto
    wp_apply wp_set_fixed wp_make s z x zs xs dx hs le $$ [$Hz $Hx] as ⟨Hz, Hx⟩
    iapply HΦ
    iexists xs
    iframe
    ipureintro
    have hy0 : ys = [] := List.eq_nil_of_length_eq_zero (by word)
    rw [hy0, natValue, Int.sub_zero]
    have l : sint.nat z.len = xs.length := by word
    exact ⟨slice_slice_trivial _, ⟨wz.1, Int.le_refl _⟩, by rw [l, List.take_length]; exact nx,
      by rw [l, List.take_length], fun _ => rfl⟩
  rw [decide_eq_false ey]
  wp_auto
  wp_method_call
  wp_auto
  rw [← hr]
  wp_apply wp_make s z.len wz.1 (.inl (by rw [← hc]; exact wz.2)) as %a Ha
  rw [ite_eq_left (show sint.Z z.len ≤ sint.Z s.cap by rw [← hc]; exact wz.2)]
  icases Ha with %ha
  rw [← hs] at ha
  subst a
  have lx := hx.1
  have ly := hy.1
  have hpos : 0 < sint.nat y.len := by word
  have bz : 0 ≤ sint.Z y.len ∧ sint.Z y.len ≤ sint.Z z.len := by word
  have bx : 0 ≤ sint.Z y.len ∧ sint.Z y.len ≤ sint.Z x.len := by word
  icases (ownSlice_split_all y.len z _ zs bz).1 $$ Hz with ⟨Hz₁, Hz₂⟩
  icases (ownSlice_split_all y.len x dx xs bx).1 $$ Hx with ⟨Hx₁, Hx₂⟩
  let zl := slice.slice z w64 (W64 0) y.len
  let xl := slice.slice x w64 (W64 0) y.len
  let n := sint.nat y.len
  have lz₁ : (zs.take n).length = n := by rw [List.length_take]; unfold n; omega
  have lx₁ : (xs.take n).length = n := by rw [List.length_take]; unfold n; omega
  ihave %ax := words_ne zl xl (zs.take n) (xs.take n) dx (by rw [lz₁]; exact hpos)
    (by rw [lx₁]; exact hpos) $$ [$Hz₁ $Hx₁]
  ihave %ay := words_ne zl y (zs.take n) ys dy (by rw [lz₁]; exact hpos) (by word) $$ [$Hz₁ $Hy]
  have sub := wp_subVV zl xl y (zs.take n) (xs.take n) ys dx dy rfl
    (slice_prefix_len z y.len).1.symm (fun h => absurd h ax) (fun h => absurd h ay)
  simp only [otherWords, ite_eq_right ax, ite_eq_right ay] at sub
  rw [ite_eq_left (by word)]
  wp_auto
  rw [ite_eq_left (by word)]
  wp_auto
  rw [ite_eq_left (by word)]
  rw [← slice_slice_trivial (V := w64) y]
  wp_apply sub $$ [$Hz₁ $Hx₁ $Hy] as %c ⟨%lo, Hlo, Hx₁, Hy, %hc⟩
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
    ihave %axh := words_ne zh xh (zs.drop n) (xs.drop n) dx
      (by rw [List.length_drop]; unfold n; word) (by rw [List.length_drop]; unfold n; word)
      $$ [$Hz₂ $Hx₂]
    have hlen : xh.len = zh.len := by unfold xh zh slice.slice; rw [hr]
    have sub' := wp_subVW zh xh c (zs.drop n) (xs.drop n) dx hlen (fun h => absurd h axh)
    simp only [otherWords, ite_eq_right axh] at sub'
    wp_apply sub' $$ [$Hz₂ $Hx₂] as %f ⟨%hi, Hhi, Hx₂, %hf⟩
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
    ihave Hx := (ownSlice_split_all y.len x dx xs bx).2 $$ [$Hx₁ $Hx₂]
    rw [decide_eq_true he]
    wp_auto
    wp_method_call
    wp_auto
    wp_apply wp_norm z _ _ $$ Hz as %r ⟨Hz, %hn⟩
    iapply HΦ
    iexists _
    iframe
    ipureintro
    exact ⟨hn.1, ⟨hn.2.1, hn.2.2.1⟩, hn.2.2.2.1, hn.2.2.2.2.trans hv, fun _ => hv⟩
  · have heq : y.len = x.len := by word
    have ln : n = xs.length := by unfold n; rw [heq, lx]
    rw [← llo] at low
    rw [llo, ln, List.take_length] at low
    rw [← ln, ← llo] at low
    obtain ⟨he, hv⟩ := no_borrow _ _ _ (Int.sub_nonneg.mpr hle) low
    ihave Hx := (ownSlice_split_all y.len x dx xs bx).2 $$ [$Hx₁ $Hx₂]
    have ez : zl = z := by unfold zl; rw [heq, ← hr, ← slice_slice_trivial (V := w64)]
    rw [ez, decide_eq_true he]
    wp_auto
    wp_method_call
    wp_auto
    wp_apply wp_norm z _ _ $$ Hlo as %r ⟨Hz, %hn⟩
    iapply HΦ
    iexists _
    iframe
    ipureintro
    exact ⟨hn.1, ⟨hn.2.1, hn.2.2.1⟩, hn.2.2.2.1, hn.2.2.2.2.trans hv, fun _ => hv⟩

theorem wp_sub_scratch
    (wp_make : nat.make.spec (GF := GF) (hG := hG))
    (wp_subVV : subVV.spec (GF := GF) (hG := hG))
    (wp_subVW : subVW.spec (GF := GF) (hG := hG))
    (wp_norm : nat.norm.spec (GF := GF) (hG := hG))
    (z x y : GoSlice) (zs xs ys : List w64) (dx dy : DFrac)
    (le : xs.length ≤ zs.length) (nx : natNormalized xs) (ny : natNormalized ys)
    (hle : natValue ys ≤ natValue xs) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ z ↦* zs ∗ x ↦*{dx} xs ∗ y ↦*{dy} ys }}
      (App (App (Val (z @!! nat.ty @!! go!"sub")) (Val #x)) (Val #y))
    {{ (r : GoSlice), RET #r; ∃ rs : List w64, z ↦* rs ∗ x ↦*{dx} xs ∗ y ↦*{dy} ys ∗
      ⌜FixedResult (GF := GF) (hG := hG) z r zs rs (natValue xs - natValue ys)⌝ }} := by
  iintro %Φ ⟨#Hpkg, Hz, Hx, Hy⟩ HΦ
  ihave %lz := ownSlice_len $$ Hz
  ihave %lx := ownSlice_len $$ Hx
  have hk : 0 ≤ sint.Z x.len ∧ sint.Z x.len ≤ sint.Z z.len := by word
  have l : (zs.take (sint.nat x.len)).length = sint.nat x.len := by rw [List.length_take]; omega
  icases (ownSlice_split_all x.len z _ zs hk).1 $$ Hz with ⟨Hlo, Htail⟩
  wp_apply wp_sub_fixed wp_make wp_subVV wp_subVW wp_norm z (slice.slice z w64 (W64 0) x.len)
    x y (zs.take (sint.nat x.len)) xs ys dx dy (by rw [(slice_prefix_len _ _).1])
    (l.trans lx.1.symm) nx ny hle $$ [$Hlo $Hx $Hy] as %r ⟨%rs, Hlo, Hx, Hy, %hr⟩
  ihave %lr := ownSlice_len $$ Hlo
  rw [(slice_prefix_len _ _).1] at lr
  ihave Hz := combine_words z x.len rs _ lr.1 hk $$ [$Hlo $Htail]
  iapply HΦ
  iexists _
  iframe
  ipureintro
  exact hr.extend hk l lr.1

end proof

end Perennial.math.big
