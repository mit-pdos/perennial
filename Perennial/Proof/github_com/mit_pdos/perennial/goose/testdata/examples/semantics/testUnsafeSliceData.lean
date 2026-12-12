/-
The proof of `testUnsafeSliceData` (a goose semantics test, `unsafe.go`).
-/
module

public import Perennial.Spec.github_com.mit_pdos.perennial.goose.testdata.examples.semantics.testUnsafeSliceData
public import Perennial.Golang.Theory.Slice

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

theorem github_com.mit_pdos.perennial.goose.testdata.examples.semantics.testUnsafeSliceData.wp_proof :
    github_com.mit_pdos.perennial.goose.testdata.examples.semantics.testUnsafeSliceData.spec
      (GF := GF) (hG := hG) := by
  intro Φ
  iintro HΦ
  wp_func_call; wp_call
  wp_auto
  wp_apply wp_slice_make2_nn (V := w8) (W64 0) as %empty ⟨Hempty, Hempty_cap, %Hempty_nn⟩
  · ipureintro; decide
  wp_apply wp_slice_make2_nn (V := w8) (W64 4) as %backing ⟨Hbacking, Hbacking_cap, %Hbacking_nn⟩
  · ipureintro; decide
  ihave %Hblen := ownSlice_len _ _ _ $$ Hbacking
  ihave %Hbwf := ownSlice_wf _ _ _ $$ Hbacking
  have hblen : sint.Z backing.len = 4 := by
    simp only [List.length_replicate] at Hblen
    word
  icases ownSlice_elem_acc (sint.Z (W64 2)) (W8 0) _ _ _ (by decide) rfl $$ Hbacking with ⟨Hb2, _⟩
  rw [ite_eq_left (by rw [hblen]; decide)]
  wp_auto
  rw [ite_eq_left (by refine ⟨by decide, by decide, ?_⟩; word)]
  wp_auto
  wp_apply wp_slice_literal (V := w8) [W8 7, W8 8]
  isplitr
  · ipureintro; rfl
  iintro %named_ptr ⟨Hnamed, -⟩
  generalize hnamed : slice.mk named_ptr _ _ = named
  ihave %Hnamed_len := ownSlice_len _ _ _ $$ Hnamed
  ihave %Hnamed_wf := ownSlice_wf _ _ _ $$ Hnamed
  have hnamed_len : sint.Z named.len = 2 := by
    simp only [List.length_cons, List.length_nil] at Hnamed_len
    word
  have hnamed_cap : 0 < sint.Z named.cap := by
    simp only [List.length_cons, List.length_nil] at Hnamed_len
    omega
  icases ownSlice_elem_acc (sint.Z 0#64) 7#8 _ _ _ (by decide) rfl $$ Hnamed with ⟨Hn0, _⟩
  wp_auto
  wp_apply wp_unsafe_slice_data (V := w8) slice.nil as %pNil %HpNil
  rw [HpNil.2.1 ⟨by decide, rfl⟩]
  wp_auto
  have hsubNil_eq : slice.slice (zero_val GoSlice) w8 (W64 0) (W64 0) = slice.nil := by
    simp only [slice.slice, zero_val, ZeroVal.zeroValDef, slice.nil, sliceIndexRef,
      show sint.Z (W64 0) = 0 from rfl, go.arrayIndexRef_0]
    rfl
  rw [hsubNil_eq]
  wp_apply wp_unsafe_slice_data (V := w8) slice.nil as %pSubNil %HpSubNil
  rw [HpSubNil.2.1 ⟨by decide, rfl⟩]
  wp_auto
  wp_apply wp_unsafe_slice_data (V := w8) empty as %pEmpty %HpEmpty
  ihave %Hempty_ptr_nn : ⌜empty.ptr ≠ null⌝ $$ [Hempty]
  · rw [ownSlice_unseal]; unfold ownSliceDef
    icases Hempty with (%Hnil | ⟨Harr, %_⟩)
    · exact absurd Hnil.1 Hempty_nn
    · iapply typedPointsto_not_null $$ Harr
  have hpEmpty_nn : pEmpty ≠ null := by
    by_cases hcap : 0 < sint.Z empty.cap
    · rw [HpEmpty.1 hcap]; exact Hempty_ptr_nn
    · exact HpEmpty.2.2 ⟨by omega, Hempty_nn⟩
  simp [hpEmpty_nn]
  wp_auto
  wp_apply wp_unsafe_slice_data (V := w8) (slice.slice backing w8 2#64 2#64) as %pSub %HpSub
  have hsub_cap : 0 < sint.Z (slice.slice backing w8 2#64 2#64).cap := by
    simp only [slice.slice]
    word
  have hpSub_eq : pSub = sliceIndexRef w8 (sint.Z 2#64) backing := by
    rw [HpSub.1 hsub_cap]
    simp [slice.slice, sliceIndexRef]
  rw [hpSub_eq, ite_eq_left (by rw [hblen]; decide)]
  wp_auto
  wp_apply wp_unsafe_slice_data (V := w8) (slice.slice backing w8 2#64 2#64) as %pSub2 %HpSub2
  have hpSub2_eq : pSub2 = sliceIndexRef w8 (sint.Z 2#64) backing := by
    rw [HpSub2.1 hsub_cap]
    simp [slice.slice, sliceIndexRef]
  rw [hpSub2_eq]
  wp_auto
  wp_apply wp_unsafe_slice_data (V := w8) named as %pNamed %HpNamed
  have hpNamed_eq : pNamed = sliceIndexRef w8 (sint.Z 0#64) named := by
    rw [HpNamed.1 hnamed_cap, sliceIndexRef, show sint.Z 0#64 = 0 from rfl, go.arrayIndexRef_0]
  rw [hpNamed_eq, ite_eq_left (by rw [hnamed_len]; decide)]
  wp_auto
  wp_func_call; wp_call
  wp_auto
  wp_apply wp_unsafe_slice_data (V := w8) named as %pGen %HpGen
  have hpGen_eq : pGen = sliceIndexRef w8 0 named := by
    rw [HpGen.1 hnamed_cap, sliceIndexRef, go.arrayIndexRef_0]
  rw [hpGen_eq]
  wp_apply IntoValTyped.wp_load (t := go.byte) _ _ _ $$ Hn0 as Hn0
  iexact HΦ

end proof

end Perennial
