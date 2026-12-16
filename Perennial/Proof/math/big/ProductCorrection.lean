/-
Subtract the low divisor from the trial product. Go extends the product
to s words if necessary, without changing the length of its stored header.
-/
module

public import Perennial.Proof.math.big.WideCorrection
public import Perennial.Proof.math.big.PaddedProduct

@[expose] public section

noncomputable section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

theorem take_of_fits (xs : List w64) (k : Nat) (h : natValue xs < radix k) :
    natValue (xs.take k) = natValue xs := by
  by_cases hl : k ≤ xs.length
  · have he := split_value xs k hl
    have hz : natValue (xs.drop k) = 0 := by
      have := natValue_nonneg (xs.drop k)
      have := natValue_nonneg (xs.take k)
      apply Classical.byContradiction
      intro hn
      have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ natValue (xs.drop k) by omega)
        (Int.le_of_lt (radix_pos k))
      omega
    rw [hz, Int.mul_zero, Int.add_zero] at he
    exact he.symm
  rw [List.take_of_length_le (by omega)]

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- Retain enough of the allocation to reconstruct it for the stack
after the high words of the product have been updated. -/
theorem wp_sub_product_low (wp_vec : subVV.spec (GF := GF) (hG := hG))
    (z r y : GoSlice) (zs ys : List w64) (dq : DFrac) (k : w64) (v : Int)
    (hp : PaddedProduct (GF := GF) (hG := hG) z r zs v)
    (hk : y.len = k) (hb : sint.Z k ≤ sint.Z z.len) (hv : natValue ys ≤ v) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ z ↦* zs ∗ y ↦*{dq} ys }}
      (App (App (App (Val (@! subVV)) (Val #(slice.slice r w64 (W64 0) k)))
        (Val #(slice.slice r w64 (W64 0) k))) (Val #y))
    {{ (c : w64), RET #c; ∃ (ps tail : List w64),
        r ↦* ps ∗ slice.slice z w64 r.len z.len ↦* tail ∗ y ↦*{dq} ys ∗
        ⌜pendingBorrow ps (sint.nat k) c (v - natValue ys) ∧
          (sint.Z r.len ≤ sint.Z k → c = W64 0)⌝ }} := by
  iintro %Φ ⟨#Hpkg, Hz, Hy⟩ HΦ
  ihave %lz := ownSlice_len $$ Hz
  ihave %ly := ownSlice_len $$ Hy
  have hr := hp.bounds
  have hm : (zs.take (sint.nat r.len)).length = sint.nat r.len := by
    rw [List.length_take, Nat.min_eq_left (by word)]
  by_cases h : sint.Z k < sint.Z r.len
  · have cut := ownSlice_split_all (GF := GF) r.len z (DFrac.own 1) zs hr
    rw [← hp.prefix_eq] at cut
    icases cut.1 $$ Hz with ⟨Hp, Htail⟩
    wp_apply wp_sub_prefix wp_vec r y _ ys dq k hk (by word) (by rw [hp.result]; exact hv)
      $$ [$Hp $Hy] as %c ⟨%ps, Hp, Hy, %hc⟩
    iapply HΦ
    iexists ps, _
    iframe
    ipureintro
    rw [hp.result] at hc
    exact ⟨hc, by omega⟩
  have he : slice.slice r w64 (W64 0) k = slice.slice z w64 (W64 0) k := by
    rw [hp.prefix_eq, slice_slice_zero _ _ _ _ (by decide)]
  rw [he]
  have hz := hp.extend (sint.nat k) (by word)
  icases (ownSlice_split_all k z _ zs ⟨by word, hb⟩).1 $$ Hz with ⟨Hlo, Hhi⟩
  wp_apply wp_inplace_subVV wp_vec _ y _ ys dq (by rw [hk, (slice_prefix_len _ _).1])
    $$ [$Hlo $Hy] as %c ⟨%lo, Hlo, Hy, %hc⟩
  rw [hz] at hc
  obtain ⟨rfl, hlo⟩ := no_borrow lo c _ (Int.sub_nonneg.mpr hv) hc.2
  ihave %ll := ownSlice_len $$ Hlo
  have le : lo.length = sint.nat k := by rw [ll.1, (slice_prefix_len _ _).1]
  ihave Hz := combine_words z k _ _ le ⟨by word, hb⟩ $$ [$Hlo $Hhi]
  let rs := lo ++ zs.drop (sint.nat k)
  have hval : natValue rs = v - natValue ys := by
    have ht := zero_suffix zs (sint.nat k) (hz.trans hp.full.symm)
    rw [show rs = _ from rfl, natValue_append, ht, Int.mul_zero, Int.add_zero, hlo]
  have cut := ownSlice_split_all (GF := GF) r.len z (DFrac.own 1) rs hr
  rw [← hp.prefix_eq] at cut
  icases cut.1 $$ Hz with ⟨Hp, Htail⟩
  iapply HΦ
  iexists _, _
  iframe
  ipureintro
  have hfit := natValue_lt_radix (zs.take (sint.nat r.len))
  rw [hm, hp.result] at hfit
  have := natValue_nonneg ys
  refine ⟨⟨by omega, ?_⟩, fun _ => rfl⟩
  rw [take_of_fits rs _ (by omega), show uint.Z (W64 0) = 0 from rfl,
    Int.mul_zero, Int.sub_zero, hval]

end Perennial.math.big
