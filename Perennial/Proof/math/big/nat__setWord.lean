/-
The proof of `math/big.nat.setWord`.
-/
module

public import Perennial.Spec.math.big.nat__setWord
public import Perennial.Proof.math.big.Make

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

theorem math.big.nat.setWord.wp_proof
    (wp_make : math.big.nat.make.spec (GF := GF) (hG := hG)) :
    math.big.nat.setWord.spec (GF := GF) (hG := hG) := fun s ws x => by
  have wp_make := math.big.wp_make_owned wp_make
  wp_start as ⟨Hs, Hc⟩
  ihave %hw := ownSlice_wf $$ Hs
  wp_auto
  wp_if_destruct
  · rw [ite_eq_left (by word)]
    wp_auto
    icases ownSlice_slice_with_cap (W64 0) (W64 0) s ws ⟨by decide, by decide, hw.1⟩
      $$ [$Hs $Hc] with ⟨-, Hr, Hrc⟩
    simp only [subslice, show sint.nat (W64 0) = 0 from rfl, List.take_zero, List.drop_zero]
    iapply HΦ
    iframe
    unfold math.big.backing; ileft; ipureintro; rw [(slice_prefix_len _ _).1]
  wp_method_call
  wp_auto
  wp_apply wp_make s ws (W64 1) (by decide) (.inr (by decide)) s rfl rfl $$ [$Hs $Hc]
    as %r ⟨%vs, Hr, Hrc, Ho, Hoc, %hr⟩
  ihave Hb := math.big.backing.make s r ws (W64 1) (fun h => by
    conv => rhs; rw [hr.1]
    exact (hr.2 h).1) $$ [$Ho $Hoc]
  ihave %hv := ownSlice_len $$ Hr
  have hl : vs.length = 1 := by rw [hv.1, hr.1]; rfl
  rw [ite_eq_right Hif, ite_eq_left (by rw [hr.1]; decide)]
  wp_apply wp_store_slice_index r (sint.Z (W64 0)) vs x $$ [Hr] as Hr
  · iframe; ipureintro; rw [hl]; decide
  obtain ⟨w, rfl⟩ := List.length_eq_one_iff.mp hl
  iapply HΦ
  iframe

end proof

end Perennial
