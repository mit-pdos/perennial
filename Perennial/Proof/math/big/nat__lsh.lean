/-
The proof of `math/big.nat.lsh`.
-/
module

public import Perennial.Spec.math.big.nat__lsh
public import Perennial.Spec.math.big.same
public import Perennial.Spec.math.big.alias
public import Perennial.Spec.math.big.nat__set
public import Perennial.Proof.math.big.Make
public import Perennial.Spec.math.big.lshVU
public import Perennial.Proof.math.big.LeftShift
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

theorem math.big.nat.lsh.wp_proof
    (wp_same : math.big.same.spec (GF := GF) (hG := hG))
    (wp_alias : math.big.alias.spec (GF := GF) (hG := hG))
    (wp_set : math.big.nat.set.spec (GF := GF) (hG := hG))
    (wp_make : math.big.nat.make.spec (GF := GF) (hG := hG))
    (wp_lshVU : math.big.lshVU.spec (GF := GF) (hG := hG))
    (wp_norm : math.big.nat.norm.spec (GF := GF) (hG := hG)) :
    math.big.nat.lsh.spec (GF := GF) (hG := hG) := fun s x ws xs d u ha nx => by
  wp_start as ⟨Hs, Hc, Hx⟩
  ihave %hx := operand_info s x ws xs d ha $$ [$Hs $Hx]
  ihave %hs := ownSlice_wf $$ Hs
  unfold maxAddr at hx
  wp_auto
  by_cases hu : u = W64 0
  focus
    rw [decide_eq_true hu]
    wp_auto
    wp_apply wp_same s x
    wp_if_destruct
    · ihave %he := same_words s x ws xs d ha Hif $$ [$Hs $Hx]
      iapply HΦ
      iexists ws
      ihave Hb : (backing s s : IProp GF) $$ []
      · unfold backing; ileft; ipureintro; exact slice_slice_trivial s
      iframe
      ipureintro
      rw [he, hu]
      exact ⟨nx, by simp⟩
    wp_apply wp_alias s x
    wp_if_destruct
    rotate_left
    · wp_method_call
      wp_auto
      wp_apply wp_set s ws x xs d ha s rfl rfl $$ [$Hs $Hc $Hx] as %r ⟨Hr, Hrc, Hb, Hx⟩
      iapply HΦ
      iexists xs
      iframe
      ipureintro
      rw [hu]
      exact ⟨nx, by simp⟩
  rotate_left
  focus
    rw [decide_eq_false hu]
    wp_auto
  all_goals
    wp_if_destruct
    · rw [ite_eq_left (by word)]
      wp_auto
      icases ownSlice_slice_with_cap (W64 0) (W64 0) s ws ⟨by decide, by decide, hs.1⟩
        $$ [$Hs $Hc] with ⟨-, Hr, Hrc⟩
      simp only [subslice, show sint.nat (W64 0) = 0 from rfl, List.take_zero, List.drop_zero]
      iapply HΦ
      iexists []
      ihave Hb : (backing s (slice.slice s w64 (W64 0) (W64 0)) : IProp GF) $$ []
      · unfold backing; ileft; ipureintro; rw [(slice_prefix_len _ _).1]
      iframe
      ipureintro
      have he : xs = [] := List.eq_nil_of_length_eq_zero (by word)
      exact ⟨by unfold natNormalized; decide, by simp [he, natValue]⟩
    wp_method_call
    wp_auto
    let k := u / W64 64
    let n := x.len + k
    have hk : 0 ≤ sint.Z k := by unfold k; word
    have hl : sint.nat k + xs.length = sint.nat n := by unfold n k; word
    have hn : sint.Z n = sint.Z k + sint.Z x.len := by unfold n k; word
    have hp : 0 < xs.length := by word
    have hm : 0 ≤ sint.Z (n + W64 1) ∧ sint.Z (n + W64 1) + 4 < 2 ^ 63 := by unfold n k; word
    have wp_make := math.big.wp_make_owned wp_make
    wp_apply wp_make s ws (n + W64 1) hm.1 (.inr hm.2) s rfl rfl $$ [$Hs $Hc]
      as %z ⟨%zs, Hz, Hc, Ho, Hoc, %hr⟩
    ihave %hz := ownSlice_len $$ Hz
    ihave %wz := ownSlice_wf $$ Hz
    have hb : 0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z n ∧ sint.Z n ≤ sint.Z z.len := by word
    have lz : zs.length = sint.nat n + 1 := by rw [hz.1]; word
    have lp : (zs.take (sint.nat k)).length = sint.nat k := by
      rw [List.length_take, Nat.min_eq_left (by omega)]
    icases split_old_words s ws (n + W64 1) $$ Ho with ⟨Ho, Hother⟩
    ihave Hoc : (oldCap s (n + W64 1) : IProp GF) $$ [Hoc]
    · unfold oldCap; iexact Hoc
    ihave Hother : (oldHalf s ws (n + W64 1) : IProp GF) $$ [Hother]
    · unfold oldHalf; iexact Hother
    icases borrow_operand s x z ws xs zs d (n + W64 1) ha (by word) hr.2 $$ [$Hx $Ho] with ⟨Hx, Hrestore, %rx⟩
    wp_if_destruct
    all_goals
      rw [show x.len + u / W64 64 - x.len = k by unfold k; word,
        ite_eq_left ⟨hk, hb.2.1, by change sint.Z n ≤ sint.Z z.cap; omega⟩]
      wp_auto
    focus
      have ha' : resizedInput d s (n + W64 1) = none →
          x = slice.slice z w64 (W64 0) x.len ∧ xs = zs.take xs.length := by
        intro h
        exact ⟨resized_prefix _ _ _ _ _ _ _ ha (fun h => (hr.2 h).1) h, (rx h).2⟩
      wp_apply wp_shift_copy z x zs xs _ k n hb hl (by word) (by omega) ha' $$ [$Hz $Hx]
        as %m ⟨Hz, Hx⟩
      let c := W64 0
      let rs := xs
      have lr : rs.length = xs.length := rfl
      have hv : natValue rs + radix rs.length * uint.Z c = natValue xs * 2 ^ (u % W64 64).toNat := by
        rw [Hif]; simp [rs, c, uint.Z]
    rotate_left
    focus
      wp_apply wp_shift_left wp_lshVU z x zs xs _ k n (u % W64 64) hb hl (by unfold n; word)
        hp (by word) rx $$ [$Hz $Hx] as %c ⟨%rs, Hz, Hx, %hv⟩
      obtain ⟨lr, hv⟩ := hv
    all_goals
      rw [ite_eq_left (show 0 ≤ sint.Z n ∧ sint.Z n < sint.Z z.len by word)]
      let pref := zs.take (sint.nat k)
      let buf := pref ++ rs ++ zs.drop (sint.nat n)
      have lb : (pref ++ rs).length = sint.nat n := by rw [List.length_append, lr, ← hl, lp]
      wp_apply wp_store_slice_index z (sint.Z n) buf c $$ [Hz] as Hz
      · iframe; ipureintro
        have le : buf.length = sint.nat n + 1 := by
          unfold buf; rw [List.length_append, lb, List.length_drop]; omega
        rw [le]; word
      have he : buf.set (sint.Z n).toNat c = pref ++ (rs ++ [c]) := by
        obtain ⟨w, hw⟩ := List.length_eq_one_iff.mp
          (show (zs.drop (sint.nat n)).length = 1 by rw [List.length_drop]; omega)
        change ((pref ++ rs) ++ zs.drop (sint.nat n)).set (sint.nat n) c = _
        rw [hw, List.set_append_right _ _ (Nat.le_of_eq lb), lb, Nat.sub_self, ← List.append_assoc]
        rfl
      rw [he, show x.len + u / W64 64 - x.len = k by unfold k; word, ite_eq_left (by word)]
      icases (ownSlice_split_all k z _ _ ⟨hk, by omega⟩).1 $$ Hz with ⟨Hlo, Hhi⟩
      have le : pref.length = sint.nat k := lp
      rw [← le, List.take_left, List.drop_left]
      wp_apply wp_slice_clear $$ Hlo as Hlo
      ihave Hz := combine_words z k _ _ (by rw [List.length_replicate, le]) ⟨hk, by omega⟩
        $$ [$Hlo $Hhi]
      wp_method_call
      wp_auto
      wp_apply math.big.wp_norm_owned wp_norm _ _ $$ [$Hz $Hc] as %r ⟨%vs, Hr, Hrc, %he'⟩
      icases Hrestore $$ Hx with ⟨Hx, Hhalf⟩
      ihave Hb := backing.normalize s z r ws (n + W64 1) (fun h => (hr.2 h).1) he'.1 $$ [$Hhalf $Hother $Hoc]
      iapply HΦ
      iexists vs
      iframe
      ipureintro
      exact ⟨he'.2.2.1, he'.2.2.2.trans (shifted_value rs xs c u pref.length
        (by rw [le]; unfold k; word) hv)⟩

end proof

end Perennial
