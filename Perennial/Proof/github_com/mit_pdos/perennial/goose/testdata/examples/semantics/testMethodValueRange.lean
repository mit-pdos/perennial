/-
The proof of `testMethodValueRange` (a goose semantics test, `method_values.go`).
-/
module

public import Perennial.Spec.github_com.mit_pdos.perennial.goose.testdata.examples.semantics.testMethodValueRange

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std OFE

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.perennial.goose.testdata.examples.semantics.Assumptions]

theorem github_com.mit_pdos.perennial.goose.testdata.examples.semantics.testMethodValueRange.wp_proof :
    github_com.mit_pdos.perennial.goose.testdata.examples.semantics.testMethodValueRange.spec (GF := GF) (hG := hG) := by
  let get (x : w64) : GoFunc := methods savedReceiver.ty go!"get" #(savedReceiver.mk x)
  intro Φ
  iintro HΦ
  wp_func_call
  wp_call
  wp_auto
  wp_apply wp_slice_literal (V := savedReceiver)
    [savedReceiver.mk (W64 1), savedReceiver.mk (W64 2), savedReceiver.mk (W64 3)]
  isplitr
  · ipureintro; rfl
  iintro %vs_l ⟨Hvs, -⟩
  generalize hvs : slice.mk vs_l _ _ = vs
  ihave %Hlen := ownSlice_len _ _ _ $$ Hvs
  wp_auto
  ihave HI : (∃ (i : w64) (v : savedReceiver) (fs : GoSlice),
      "i" ∷ i_ptr ↦ i ∗
      "v" ∷ v_ptr ↦ v ∗
      "fs" ∷ fs_ptr ↦ fs ∗
      "Hfs" ∷ fs ↦* [get (W64 1), get (W64 2), get (W64 3)].take (sint.nat i) ∗
      "Hcap" ∷ ownSliceCap GoFunc fs (DFrac.own 1) ∗
      "Hvs" ∷ vs ↦* [savedReceiver.mk (W64 1), savedReceiver.mk (W64 2), savedReceiver.mk (W64 3)] ∗
      "%Hi" ∷ ⌜0 ≤ sint.Z i ∧ sint.Z i ≤ 3⌝ : IProp GF) $$ [i v fs Hvs]
  · iexists _, _, _
    iframe
    isplitr
    · rw [show sint.nat (W64 0) = 0 from rfl, List.take_zero]
      iapply ownSlice_nil
    isplitr
    · iapply ownSliceCap_nil
    ipureintro; decide
  wp_for HI
  have hlen3 : sint.Z vs.len = 3 := by simp at Hlen; word
  wp_if_destruct
  · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨Hi.1, Hif⟩)]
    have hcase : sint.Z i = 0 ∨ sint.Z i = 1 ∨ sint.Z i = 2 := by omega
    obtain ⟨x, hx, htake⟩ : ∃ x : w64,
        [savedReceiver.mk (W64 1), savedReceiver.mk (W64 2), savedReceiver.mk (W64 3)][(sint.Z i).toNat]?
          = some (savedReceiver.mk x) ∧
        [get (W64 1), get (W64 2), get (W64 3)].take (sint.nat i) ++ [get x] =
          [get (W64 1), get (W64 2), get (W64 3)].take (sint.nat (i + W64 1)) := by
      have hs : sint.nat (i + W64 1) = sint.nat i + 1 := by word
      rw [hs]
      rcases hcase with h | h | h
      · exact ⟨W64 1, by rw [h]; rfl, by rw [show sint.nat i = 0 by word]; rfl⟩
      · exact ⟨W64 2, by rw [h]; rfl, by rw [show sint.nat i = 1 by word]; rfl⟩
      · exact ⟨W64 3, by rw [h]; rfl, by rw [show sint.nat i = 2 by word]; rfl⟩
    wp_apply wp_load_slice_index _ _ _ _ (savedReceiver.mk x) (by omega) $$ [Hvs] with Hvs
    · iframe; ipureintro; exact hx
    wp_apply wp_slice_literal (V := GoFunc) [get x]
    isplitr
    · ipureintro; rfl
    iintro %sl ⟨Hsl, -⟩
    wp_auto
    wp_apply wp_slice_append (V := GoFunc) _ _ _ [get x] _ $$ [$Hfs $Hcap $Hsl] with %fs' ⟨Hfs, Hcap, -⟩
    wp_for_post
    iframe
    iexists _, _, _
    iframe
    rw [htake]
    iframe
    ipureintro; word
  · rw [show sint.nat i = 3 by word]
    ihave %Hflen := ownSlice_len _ _ _ $$ Hfs
    have hflen : sint.Z fs.len = 3 := by simp at Hflen; word
    rw [show fs.len = W64 3 by word]
    wp_auto
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by decide, by rw [hflen]; decide⟩)]
    wp_apply wp_load_slice_index fs (sint.Z (W64 0)) _ _ (get (W64 1)) (by decide) $$ [Hfs] with Hfs
    · iframe; ipureintro; rfl
    wp_method_call
    wp_call
    wp_auto
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by decide, by rw [hflen]; decide⟩)]
    wp_apply wp_load_slice_index fs (sint.Z (W64 1)) _ _ (get (W64 2)) (by decide) $$ [Hfs] with Hfs
    · iframe; ipureintro; rfl
    wp_method_call
    wp_call
    wp_auto
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by decide, by rw [hflen]; decide⟩)]
    wp_apply wp_load_slice_index fs (sint.Z (W64 2)) _ _ (get (W64 3)) (by decide) $$ [Hfs] with Hfs
    · iframe; ipureintro; rfl
    wp_method_call
    wp_call
    wp_auto
    iexact HΦ

end proof

end Perennial
