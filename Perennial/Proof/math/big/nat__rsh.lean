/-
The proof of `math/big.nat.rsh`.
-/
module

public import Perennial.Spec.math.big.nat__rsh
public import Perennial.Spec.math.big.same
public import Perennial.Spec.math.big.alias
public import Perennial.Spec.math.big.nat__set
public import Perennial.Proof.math.big.Make
public import Perennial.Spec.math.big.rshVU
public import Perennial.Proof.math.big.Normalize
public import Perennial.Proof.math.big.ShiftWords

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

theorem math.big.nat.rsh.wp_proof
    (wp_same : math.big.same.spec (GF := GF) (hG := hG))
    (wp_alias : math.big.alias.spec (GF := GF) (hG := hG))
    (wp_set : math.big.nat.set.spec (GF := GF) (hG := hG))
    (wp_make : math.big.nat.make.spec (GF := GF) (hG := hG))
    (wp_rshVU : math.big.rshVU.spec (GF := GF) (hG := hG))
    (wp_norm : math.big.nat.norm.spec (GF := GF) (hG := hG)) :
    math.big.nat.rsh.spec (GF := GF) (hG := hG) := fun s x ws xs d u ha nx => by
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
    let n := x.len - u / W64 64
    have hd : (u / W64 64).toNat = sint.nat (u / W64 64) := by word
    have hn : sint.Z n = xs.length - ((u / W64 64).toNat : _root_.Int) := by unfold n; word
    have hv : natValue xs / 2 ^ u.toNat =
        natValue (xs.drop (sint.nat (u / W64 64))) / 2 ^ (u % W64 64).toNat := by
      rw [shift_parts u, shift_drop, hd]
    rw [hv]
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
      rw [List.drop_eq_nil_of_le (by word)]
      exact ⟨by unfold natNormalized; decide, by simp [natValue]⟩
    wp_method_call
    wp_auto
    let k := u / W64 64
    have hn' : 0 < sint.Z n ∧ sint.Z n ≤ sint.Z x.len := by unfold n; word
    have hk : 0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z x.len := by unfold k; word
    have len : (xs.drop (sint.nat k)).length = sint.nat n := by
      rw [List.length_drop]; unfold n k; word
    have pos : 0 < (xs.drop (sint.nat k)).length := by rw [len]; word
    have hsx : (slice.slice x w64 k x.len).len = n := rfl
    cases d with
    | none =>
      obtain ⟨rfl, rfl⟩ := ha rfl
      have hb : sint.Z n ≤ sint.Z x.cap := by omega
      wp_apply wp_make x n (by omega) (.inl hb) as %z He
      rw [ite_eq_left hb]
      icases He with %he
      ihave Hz := Hs
      subst z
      wp_if_destruct
      all_goals
        rw [show x.len - (x.len - u / W64 64) = k by unfold k; word,
          ite_eq_left ⟨hk.1, hk.2, hx.2.1⟩]
        wp_auto
      · wp_apply wp_slice_copy_within x xs (W64 0) n k x.len ⟨by decide, by word, hn'.2⟩
          ⟨hk.1, hk.2, by omega⟩ $$ Hz as %c ⟨-, Hz⟩
        have lx : sint.nat x.len = xs.length := by word
        have ln : xs.length - sint.nat k = sint.nat n := by unfold n k; word
        have le : sint.nat n ≤ xs.length := by omega
        simp only [subslice, Nat.sub_zero, List.take_zero,
          List.drop_zero, ln, lx, List.take_length, List.nil_append,
          List.drop_eq_nil_of_le (show (xs.take (sint.nat n)).length ≤ sint.nat n by simp only [List.length_take]; omega),
          List.append_nil, List.take_of_length_le (Nat.le_of_eq len)]
        icases (ownSlice_split_all n x _ _ ⟨by omega, hn'.2⟩).1 $$ Hz with ⟨Hz, Hhi⟩
        rw [← len, List.take_left, List.drop_left]
        ihave Hcap := ownSlice_slice_absorb_capacity x _ (W64 0) n
          ⟨by decide, by word, hn'.2⟩ $$ [$Hhi $Hc]
        wp_method_call
        wp_auto
        wp_apply math.big.wp_norm_owned wp_norm _ _ $$ [$Hz $Hcap] as %r ⟨%rs, Hr, Hrc, %hv'⟩
        ihave Hb : (backing x r : IProp GF) $$ []
        · unfold backing; ileft; ipureintro; exact hv'.1.trans (by rw [slice_slice_zero _ _ _ _ (by decide)])
        iapply HΦ
        iexists rs
        iframe
        ipureintro
        rw [Hif]
        exact ⟨hv'.2.2.1, by simpa [k] using hv'.2.2.2⟩
      icases (ownSlice_split_all n x _ _ ⟨by omega, hn'.2⟩).1 $$ Hz with ⟨Hz, Hhi⟩
      have hlen : (xs.drop (sint.nat k)).length = (xs.take (sint.nat n)).length := by
        rw [len, List.length_take, Nat.min_eq_left (by word)]
      wp_apply wp_rshVU _ _ _ _ _ _ _ (u % W64 64)
        (hsx.trans (slice_prefix_len _ _).1.symm) hlen pos (by word)
        (shift_source_right x xs n k (by omega) hk.1) $$ [$Hz $Hhi]
        as %c ⟨%vs, Hz, Hhi, %he⟩
      ihave Hcap := ownSlice_slice_absorb_capacity x _ (W64 0) n
        ⟨by decide, by word, hn'.2⟩ $$ [$Hhi $Hc]
      wp_method_call
      wp_auto
      wp_apply math.big.wp_norm_owned wp_norm _ _ $$ [$Hz $Hcap] as %r ⟨%rs, Hr, Hrc, %hv'⟩
      ihave Hb : (backing x r : IProp GF) $$ []
      · unfold backing; ileft; ipureintro; exact hv'.1.trans (by rw [slice_slice_zero _ _ _ _ (by decide)])
      iapply HΦ
      iexists rs
      iframe
      ipureintro
      exact ⟨hv'.2.2.1, hv'.2.2.2.trans he⟩
    | some dq =>
      have wp_make := math.big.wp_make_owned wp_make
      wp_apply wp_make s ws n (by omega) (.inr (by omega)) s rfl rfl $$ [$Hs $Hc]
        as %z ⟨%zs, Hz, Hc, Ho, Hoc, %hr⟩
      ihave Hback := backing.make s z ws n (fun h => by
        conv => rhs; rw [hr.1]
        exact (hr.2 h).1) $$ [$Ho $Hoc]
      ihave %hz := ownSlice_len $$ Hz
      have lz : (xs.drop (sint.nat k)).length = zs.length := by rw [hz.1, hr.1, len]
      simp only [operand]
      icases (ownSlice_split_all k x dq xs hk).1 $$ Hx with ⟨Hlo, Hhi⟩
      wp_if_destruct
      all_goals
        rw [show x.len - (x.len - u / W64 64) = k by unfold k; word,
          ite_eq_left ⟨hk.1, hk.2, hx.2.1⟩]
        wp_auto
      · wp_apply wp_slice_copy z zs _ _ dq $$ [$Hz $Hhi] as %c ⟨-, Hz, Hhi⟩
        simp only [← lz, List.take_length, List.drop_eq_nil_of_le (Nat.le_of_eq lz.symm), List.append_nil]
        wp_method_call
        wp_auto
        wp_apply math.big.wp_norm_owned wp_norm _ _ $$ [$Hz $Hc] as %r ⟨%rs, Hr, Hrc, %hv'⟩
        ihave Hb := backing.trans s z r hs $$ [Hback]
        · iframe Hback; unfold backing; ileft; ipureintro; exact hv'.1
        iapply HΦ
        iexists rs
        iframe
        isplitl
        · iapply (ownSlice_split_all k x dq xs hk).2
          iframe
        ipureintro
        rw [Hif]
        exact ⟨hv'.2.2.1, by simpa [k] using hv'.2.2.2⟩
      wp_apply wp_rshVU z _ _ zs _ _ dq (u % W64 64) (hsx.trans hr.1.symm) lz pos
        (by word) (fun i w hi => .inr ⟨i, hi, rfl⟩) $$ [$Hz $Hhi]
        as %c ⟨%vs, Hz, Hhi, %he⟩
      wp_method_call
      wp_auto
      wp_apply math.big.wp_norm_owned wp_norm _ _ $$ [$Hz $Hc] as %r ⟨%rs, Hr, Hrc, %hv'⟩
      ihave Hb := backing.trans s z r hs $$ [Hback]
      · iframe Hback; unfold backing; ileft; ipureintro; exact hv'.1
      iapply HΦ
      iexists rs
      iframe
      isplitl
      · iapply (ownSlice_split_all k x dq xs hk).2
        iframe
      ipureintro
      exact ⟨hv'.2.2.1, hv'.2.2.2.trans he⟩

end proof

end Perennial
