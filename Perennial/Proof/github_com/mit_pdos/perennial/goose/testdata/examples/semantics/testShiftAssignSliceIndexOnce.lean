/-
The proof of `testShiftAssignSliceIndexOnce` (a goose semantics test, `evalorder.go`).
-/
module

public import Perennial.Spec.github_com.mit_pdos.perennial.goose.testdata.examples.semantics.testShiftAssignSliceIndexOnce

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

theorem github_com.mit_pdos.perennial.goose.testdata.examples.semantics.testShiftAssignSliceIndexOnce.wp_proof :
    github_com.mit_pdos.perennial.goose.testdata.examples.semantics.testShiftAssignSliceIndexOnce.spec (GF := GF) (hG := hG) := by
  intro Φ
  iintro HΦ
  wp_func_call
  wp_call
  wp_auto
  wp_apply wp_slice_literal (V := w64) [W64 1, W64 5]
  isplitr
  · ipureintro; rfl
  iintro %ptr ⟨Hs, -⟩
  generalize slice.mk ptr _ _ = s
  ihave %Hlen := ownSlice_len _ _ _ $$ Hs
  have hlen : sint.Z s.len = 2 := by simp at Hlen; word
  steps
  rw [ite_eq_left (by rw [hlen]; decide)]
  wp_apply wp_load_slice_index s (sint.Z (0 : w64)) _ _ (W64 1) (by decide) $$ [Hs] as Hs
  · iframe; ipureintro; rfl
  wp_apply wp_store_slice_index s (sint.Z (0 : w64)) _ _ $$ [Hs] as Hs
  · iframe; ipureintro; decide
  steps
  rw [ite_eq_left (by rw [hlen]; decide)]
  wp_apply wp_load_slice_index s (sint.Z (W64 0)) _ _ (W64 8) (by decide) $$ [Hs] as Hs
  · iframe; ipureintro; rfl
  steps
  rw [ite_eq_left (by rw [hlen]; decide)]
  wp_apply wp_load_slice_index s (sint.Z (W64 1)) _ _ (W64 5) (by decide) $$ [Hs] as Hs
  · iframe; ipureintro; rfl
  iexact HΦ

end proof

end Perennial
