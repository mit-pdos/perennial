/-
The proof of `slices.swapRangeCmpFunc`.
-/
module

public import Perennial.Spec.slices.swapRangeCmpFunc

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : slices.Assumptions]

theorem slices.swapRangeCmpFunc.wp_proof :
    slices.swapRangeCmpFunc.spec (GF := GF) (hG := hG) := by
  intro E _ _ Et _ data a b n cmp xs
  wp_start as H
  iNamed H
  wp_auto
  ihave HI : (∃ (i_val : w64) (xs1 : List E),
      "Hxs" ∷ data ↦* xs1 ∗
      "i" ∷ i_ptr ↦ i_val ∗
      "%Hi" ∷ ⌜0 ≤ sint.Z i_val ∧ sint.Z i_val ≤ sint.Z n⌝ ∗
      "%Hswap" ∷ ⌜Reindexed (swapIdx (sint.nat a) (sint.nat b) (sint.nat i_val)) xs xs1⌝ :
      IProp GF) $$ [Hxs i]
  · iexists _, xs
    iframe
    ipureintro
    refine ⟨by word, reindexed_id xs (fun t => ?_)⟩
    rw [show sint.nat (W64 0) = 0 by decide]
    unfold swapIdx; (repeat' split) <;> omega
  wp_for HI
  have Hl := Hswap.1
  wp_if_destruct
  · ihave %Hlen := ownSlice_len _ _ _ $$ Hxs
    list_elem xs1 (sint.nat (a + i_val)) as xa
    list_elem xs1 (sint.nat (b + i_val)) as xb
    slice_index_if
    wp_auto
    slice_index_if
    wp_auto
    slice_index_if
    wp_apply wp_load_slice_index data (sint.Z (b + i_val)) xs1 _ xb (by word) $$ [Hxs] with Hxs
    · iframe Hxs; ipureintro; exact Hxb_lookup
    slice_index_if
    wp_apply wp_load_slice_index data (sint.Z (a + i_val)) xs1 _ xa (by word) $$ [Hxs] with Hxs
    · iframe Hxs; ipureintro; exact Hxa_lookup
    wp_pures
    wp_apply wp_store_slice_index data (sint.Z (a + i_val)) xs1 xb $$ [Hxs] with Hxs
    · iframe Hxs; ipureintro; constructor <;> word
    wp_pures
    wp_apply wp_store_slice_index data (sint.Z (b + i_val)) _ xa $$ [Hxs] with Hxs
    · iframe Hxs; ipureintro; simp only [List.length_set]; constructor <;> word
    wp_for_post
    iframe
    iexists (i_val + W64 1), _
    iframe
    ipureintro
    refine ⟨by word, Hswap.trans (reindexed_set2 xs1 _ _ xa xb Hxa_lookup Hxb_lookup) ?_⟩
    intro t
    have e1 : sint.nat (a + i_val) = sint.nat a + sint.nat i_val := by word
    have e2 : sint.nat (b + i_val) = sint.nat b + sint.nat i_val := by word
    have e3 : sint.nat (i_val + W64 1) = sint.nat i_val + 1 := by word
    have e4 : sint.nat a + sint.nat n ≤ sint.nat b := by word
    have e5 : sint.nat i_val < sint.nat n := by word
    simp only [sint_toNat]
    rw [e1, e2, e3]
    unfold swapIdx
    (repeat' split) <;> omega
  · have e : i_val = n := by word
    subst e
    iapply HΦ
    iframe
    ipureintro
    exact Hswap

end proof

end Perennial
