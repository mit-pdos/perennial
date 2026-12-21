/-
The proof of `math/big.nat.xor`.
-/
module

public import Perennial.Spec.math.big.nat__xor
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

theorem math.big.nat.xor.wp_proof
    (wp_make : math.big.nat.make.spec (GF := GF) (hG := hG))
    (wp_norm : math.big.nat.norm.spec (GF := GF) (hG := hG)) :
    math.big.nat.xor.spec (GF := GF) (hG := hG) := fun s x y ws xs ys dx dy ax ay => by
  have wp_make := math.big.wp_make_owned wp_make
  wp_start as ⟨Hs, Hc, Hx, Hy⟩
  ihave %hx := operand_info s x ws xs dx ax $$ [$Hs $Hx]
  ihave %hy := operand_info s y ws ys dy ay $$ [$Hs $Hy]
  ihave %hs := ownSlice_wf $$ Hs
  have bx := hx.2.2
  have by' := hy.2.2
  unfold maxAddr at bx by'
  let f := fun a b : w64 => a ^^^ b
  wp_auto
  wp_if_destruct
  focus
    let m := y.len
    let n := x.len
  rotate_left
  focus
    let m := x.len
    let n := y.len
  rotate_left
  all_goals
    have hm : 0 ≤ sint.Z m ∧ sint.Z m + 4 < 2 ^ 63 := by unfold m; omega
    have hn : 0 ≤ sint.Z n ∧ sint.Z n ≤ sint.Z m ∧
        sint.Z n ≤ sint.Z x.len ∧ sint.Z n ≤ sint.Z y.len := by unfold n m; omega
    wp_method_call
    wp_auto
    wp_apply wp_make s ws m hm.1 (.inr hm.2) s rfl rfl $$ [$Hs $Hc] as %z ⟨%zs, Hz, Hzc, Ho, Hoc, %hr⟩
    ihave %hz := ownSlice_len $$ Hz
    have lz : zs.length = sint.nat m := by rw [hz.1, hr.1]
    icases split_old_words s ws m $$ Ho with ⟨Ho₁, Ho₂⟩
    icases borrow_resized s x z ws xs zs dx m ax lz hr.2 $$ [$Hx $Ho₁] with ⟨Hx, Hrx, %rx⟩
    icases borrow_resized s y z ws ys zs dy m ay lz hr.2 $$ [$Hy $Ho₂] with ⟨Hy, Hry, %ry⟩
    ihave HI : (∃ (j : w64) (rs : List w64),
        "i" ∷ i_ptr ↦ j ∗ "Hz" ∷ z ↦* rs ∗
        "%Hj" ∷ ⌜0 ≤ sint.Z j ∧ sint.Z j ≤ sint.Z n ∧ rs.length = zs.length ∧
          (∀ u, u < sint.nat j → wordAt rs u = f (wordAt xs u) (wordAt ys u)) ∧
          (∀ u, sint.nat j ≤ u → rs[u]? = zs[u]?)⌝ : IProp GF) $$ [i Hz]
    · iexists W64 0, zs
      iframe
      ipureintro
      exact ⟨by decide, by word, rfl, by simp [sint.nat], fun _ _ => rfl⟩
    wp_for HI
    wp_if_destruct
    · obtain ⟨hj, _, lr, hp, ht⟩ := Hj
      have hjn : sint.Z j < sint.Z n := Hif
      let t := sint.nat j
      have iz : t < zs.length := by unfold t; rw [lz]; word
      have ix : t < xs.length := by unfold t; word
      have iy : t < ys.length := by unfold t; word
      let a := xs[t]
      let b := ys[t]
      have bz : 0 ≤ sint.Z j ∧ sint.Z j < sint.Z z.len := by rw [hr.1]; omega
      rw [ite_eq_left (show 0 ≤ sint.Z j ∧ sint.Z j < sint.Z x.len by omega)]
      wp_apply wp_read_operand z x rs xs _ _ a hj (List.getElem?_eq_getElem ix)
        (fun h => ⟨(rx h).1, (ht t (Nat.le_refl _)).trans ((rx h).2 t ix iz)⟩)
        $$ [$Hz $Hx] as ⟨Hz, Hx⟩
      rw [ite_eq_left (show 0 ≤ sint.Z j ∧ sint.Z j < sint.Z y.len by omega)]
      wp_apply wp_read_operand z y rs ys _ _ b hj (List.getElem?_eq_getElem iy)
        (fun h => ⟨(ry h).1, (ht t (Nat.le_refl _)).trans ((ry h).2 t iy iz)⟩)
        $$ [$Hz $Hy] as ⟨Hz, Hy⟩
      rw [ite_eq_left bz]
      wp_apply wp_store_slice_index z (sint.Z j) rs (f a b) $$ [Hz] as Hz
      · iframe; ipureintro; word
      wp_for_post
      iframe
      iexists j + W64 1, rs.set t (f a b)
      iframe
      ipureintro
      rw [show sint.nat (j + W64 1) = t + 1 by unfold t; word]
      refine ⟨by word, by word, by simp [lr], ?_, ?_⟩
      · intro u hu
        by_cases he : t = u
        · subst u
          rw [wordAt_eq xs _ ix, wordAt_eq ys _ iy, wordAt, List.getElem?_set_self (by omega)]
          rfl
        unfold wordAt
        rw [List.getElem?_set_ne he]
        exact hp u (by change u < t; omega)
      intro u hu
      rw [List.getElem?_set_ne (by omega)]
      exact ht u (Nat.le_of_succ_le hu)
    obtain ⟨_, hj, lr, hp, ht⟩ := Hj
    have hjn : ¬sint.Z j < sint.Z n := Hif
    have he : sint.nat j = sint.nat n := by word
    rw [he] at hp ht
  focus
    ihave %wz := ownSlice_wf $$ Hz
    have hl : y.len = z.len := hr.1.symm
    have hkm : 0 ≤ sint.Z n ∧ sint.Z n ≤ sint.Z z.len := by rw [hr.1]; omega
    have lm : ys.length = zs.length := by rw [lz]; unfold m; word
    have ha : resizedInput dy s m = none →
        y = z ∧ ∀ u, sint.nat n ≤ u → rs[u]? = ys[u]? := by
      intro hd
      have hpre := resized_prefix _ _ _ _ _ _ _ ay (fun h => (hr.2 h).1) hd
      rw [hl, ← slice_slice_trivial (V := w64)] at hpre
      refine ⟨hpre, ?_⟩
      intro u hu
      rw [ht u hu]
      by_cases hu' : u < zs.length
      · exact (ry hd).2 u (by omega) hu'
      rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
    rw [ite_eq_left (show 0 ≤ sint.Z n ∧ sint.Z n ≤ sint.Z m ∧ sint.Z m ≤ sint.Z z.cap by exact ⟨hn.1, hn.2.1, hr.1 ▸ wz.2⟩)]
    wp_auto
    rw [ite_eq_left (show 0 ≤ sint.Z n ∧ sint.Z n ≤ sint.Z m ∧ sint.Z m ≤ sint.Z y.cap by
      unfold m; omega)]
    have hcopy := wp_copy_tail (st := nat.ty) (t := Word.ty) (GF := GF) z y rs ys _ n hl hkm ha
    rw [hr.1] at hcopy
    wp_apply hcopy $$ [$Hz $Hy] as %cnt ⟨Hz, Hy⟩
    let us := rs.take (sint.nat n) ++ ys.drop (sint.nat n)
    have hw : ∀ u, wordAt us u = f (wordAt xs u) (wordAt ys u) := by
      intro u
      unfold us
      rw [wordAt_copy _ _ _ _ (by rw [lr, lz]; word)]
      split
      · exact hp _ (by assumption)
      rename_i hu
      unfold f
      rw [wordAt_zero xs u (by unfold n at hu; word)]
      simp
  rotate_left
  focus
    ihave %wz := ownSlice_wf $$ Hz
    have hl : x.len = z.len := hr.1.symm
    have hkm : 0 ≤ sint.Z n ∧ sint.Z n ≤ sint.Z z.len := by rw [hr.1]; omega
    have lm : xs.length = zs.length := by rw [lz]; unfold m; word
    have ha : resizedInput dx s m = none →
        x = z ∧ ∀ u, sint.nat n ≤ u → rs[u]? = xs[u]? := by
      intro hd
      have hpre := resized_prefix _ _ _ _ _ _ _ ax (fun h => (hr.2 h).1) hd
      rw [hl, ← slice_slice_trivial (V := w64)] at hpre
      refine ⟨hpre, ?_⟩
      intro u hu
      rw [ht u hu]
      by_cases hu' : u < zs.length
      · exact (rx hd).2 u (by omega) hu'
      rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
    rw [ite_eq_left (show 0 ≤ sint.Z n ∧ sint.Z n ≤ sint.Z m ∧ sint.Z m ≤ sint.Z z.cap by exact ⟨hn.1, hn.2.1, hr.1 ▸ wz.2⟩)]
    wp_auto
    rw [ite_eq_left (show 0 ≤ sint.Z n ∧ sint.Z n ≤ sint.Z m ∧ sint.Z m ≤ sint.Z x.cap by
      unfold m; omega)]
    have hcopy := wp_copy_tail (st := nat.ty) (t := Word.ty) (GF := GF) z x rs xs _ n hl hkm ha
    rw [hr.1] at hcopy
    wp_apply hcopy $$ [$Hz $Hx] as %cnt ⟨Hz, Hx⟩
    let us := rs.take (sint.nat n) ++ xs.drop (sint.nat n)
    have hw : ∀ u, wordAt us u = f (wordAt xs u) (wordAt ys u) := by
      intro u
      unfold us
      rw [wordAt_copy _ _ _ _ (by rw [lr, lz]; word)]
      split
      · exact hp _ (by assumption)
      rename_i hu
      unfold f
      rw [wordAt_zero ys u (by unfold n at hu; word)]
      simp
  all_goals
    icases Hrx $$ Hx with ⟨Hx, Ho₁⟩
    icases Hry $$ Hy with ⟨Hy, Ho₂⟩
    wp_method_call
    wp_auto
    wp_apply math.big.wp_norm_owned wp_norm z us $$ [$Hz $Hzc] as %r ⟨%vs, Hr, Hrc, %hres⟩
    ihave Hold := recover_storage s z r ws m hs (fun h => (hr.2 h).1) hres.1 $$ [$Ho₁ $Ho₂ $Hoc]
    iapply HΦ
    iexists vs
    iframe
    ipureintro
    refine ⟨hres.2.2.1, ?_⟩
    rw [hres.2.2.2]
    apply bitwise_of_words _ f _ xs ys us hw
    intro a b k hk
    simp [f, hk]

end proof

end Perennial
