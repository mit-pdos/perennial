/-
The proof of `math/big.nat.random`.
-/
module

public import Perennial.Spec.math.big.nat__random
public import Perennial.Spec.math.big.alias
public import Perennial.Spec.math.big.nat__make
public import Perennial.Spec.math.big.nat__cmp
public import Perennial.Spec.math.big.nat__norm
public import Perennial.Proof.math.big.Make
public import Perennial.Proof.math.big.WordBounds
public import Perennial.Proof.math.big.Normalize
public import Perennial.Spec.math.rand.Rand__Uint32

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

set_option maxHeartbeats 3000000 in
theorem math.big.nat.random.wp_proof
    (wp_Uint32 : math.rand.Rand.Uint32.spec (GF := GF) (hG := hG))
    (wp_alias : math.big.alias.spec (GF := GF) (hG := hG))
    (wp_make : math.big.nat.make.spec (GF := GF) (hG := hG))
    (wp_cmp : math.big.nat.cmp.spec (GF := GF) (hG := hG))
    (wp_norm : math.big.nat.norm.spec (GF := GF) (hG := hG)) :
    math.big.nat.random.spec (GF := GF) (hG := hG) := fun s x xs dq r n hx hn => by
  wp_start as ⟨Hr, Hx, Hs⟩
  ihave %hb := math.big.words_bound $$ Hx
  unfold maxAddr at hb
  wp_auto
  wp_apply wp_alias s x
  wp_bind (If _ _ _)
  iapply (wp_wand (Φ := fun ret => iprop(⌜ret = executeVal⌝ ∗
      ∃ (t : GoSlice) (ws : List w64), z_ptr ↦ t ∗ t ↦* ws ∗ ownSliceCap w64 t (DFrac.own 1))))
    $$ [z Hs]
  · wp_if_destruct
    · isplit; · ipureintro; trivial
      iexists slice.nil, ([] : List w64)
      iframe
      isplitl []
      · iapply ownSlice_nil
      iapply ownSliceCap_nil
    rw [ite_eq_right Hif]
    icases Hs with ⟨%ws, Hs, Hc⟩
    isplit; · ipureintro; trivial
    iexists s, ws
    iframe
  iintro %ret ⟨%he, %t, %ws, z, Hs, Hc⟩
  subst ret
  wp_auto
  wp_method_call
  wp_auto
  wp_apply math.big.wp_make_owned wp_make t ws x.len (by omega) (.inr (by omega)) t rfl rfl
    $$ [$Hs $Hc] as %u ⟨%us, Hu, Hc, -, -, %hu⟩
  wp_bind (If _ _ _)
  iapply (wp_wand (Φ := fun ret => iprop(⌜ret = executeVal⌝ ∗
      ∃ b : w64, bitLengthOfMSW_ptr ↦ b))) $$ [bitLengthOfMSW]
  · wp_if_destruct <;> (isplit; · ipureintro; trivial)
    · iexists W64 64; iframe
    iexists BitVec.srem n (W64 64); iframe
  iintro %ret ⟨%he, %b, bitLengthOfMSW⟩
  subst ret
  wp_auto
  -- Each rejected sample gives back the buffer and the generator for another attempt.
  ihave HI : (∃ vs : List w64, "Hu" ∷ u ↦* vs ∗
      "Hr" ∷ math.rand.ownLocalRand r : IProp GF) $$ [Hu Hr]
  · iexists us; iframe
  wp_for HI
  rename_i gi_ptr
  irename : (gi_ptr ↦ zero_val w64 : IProp GF) => gi
  ihave HJ : (∃ (j g : w64) (rs : List w64), "i" ∷ i_ptr ↦ j ∗ "gi" ∷ gi_ptr ↦ g ∗
      "Hu" ∷ u ↦* rs ∗ "Hr" ∷ math.rand.ownLocalRand r ∗
      "%Hj" ∷ ⌜0 ≤ sint.Z j⌝ : IProp GF) $$ [i gi Hu Hr]
  · iexists W64 0, _, vs; iframe; ipureintro; decide
  wp_for HJ
  wp_if_destruct
  · ihave %hl := ownSlice_len $$ Hu
    have hi : sint.nat j < rs.length := by rw [hl.1]; word
    rw [ite_eq_left (And.intro Hj Hif)]
    wp_apply wp_load_slice_index u (sint.Z j) rs _ rs[sint.nat j] Hj $$ [Hu] as Hu
    · iframe; ipureintro; exact List.getElem?_eq_getElem hi
    wp_apply wp_Uint32 $$ Hr as %a Hr
    wp_apply wp_Uint32 $$ Hr as %c Hr
    rw [ite_eq_left (And.intro Hj Hif)]
    wp_apply wp_store_slice_index u (sint.Z j) rs _ $$ [Hu] as Hu
    · iframe; ipureintro; word
    wp_for_post
    iframe
    iexists j + W64 1, j, _
    iframe
    ipureintro; word
  have hk : 0 ≤ sint.Z (x.len - W64 1) ∧ sint.Z (x.len - W64 1) < sint.Z u.len := by
    rw [hu.1]; word
  ihave %hl := ownSlice_len $$ Hu
  have hi : sint.nat (x.len - W64 1) < rs.length := by rw [hl.1]; word
  simp only [ite_eq_left hk]
  wp_auto
  rw [ite_eq_left hk]
  wp_apply wp_load_slice_index u _ rs _ rs[sint.nat (x.len - W64 1)] hk.1 $$ [Hu] as Hu
  · iframe; ipureintro; exact List.getElem?_eq_getElem hi
  wp_apply wp_store_slice_index u _ rs _ $$ [Hu] as Hu
  · iframe; ipureintro; word
  wp_method_call
  wp_auto
  -- Equal lengths let cmp inspect the candidate before leading zeroes are removed.
  ihave %hl' := ownSlice_len $$ Hu
  ihave %lx := ownSlice_len $$ Hx
  wp_apply wp_cmp u x _ xs _ dq (by rw [hl'.1, lx.1, hu.1]; omega)
    (by rw [hl'.1, lx.1, hu.1]; omega) $$ [$Hu $Hx] as ⟨Hu, Hx⟩
  wp_if_destruct
  rotate_left
  · wp_for_post
    iframe
    iexists _
    iframe
  wp_for_post
  wp_method_call
  wp_auto
  wp_apply math.big.wp_norm_owned wp_norm u _ $$ [$Hu $Hc] as %v ⟨%ys, Hv, Hc, %hv⟩
  iapply HΦ
  iframe
  ipureintro
  refine ⟨hv.2.2.1, ?_⟩
  rw [← hv.2.2.2] at Hif
  rcases Int.lt_trichotomy (natValue ys) (natValue xs) with h | h | h
  · exact h
  · rw [h, Int.sub_self] at Hif
    exact absurd Hif (by decide)
  rw [Int.sign_eq_one_of_pos (by omega)] at Hif
  exact absurd Hif (by decide)

end proof

end Perennial
