/-
The proof of `testUnsafeString` (a goose semantics test, `unsafe.go`).
-/
module

public import Perennial.Spec.github_com.mit_pdos.perennial.goose.testdata.examples.semantics.testUnsafeString
public import Perennial.Golang.Theory.UnsafeString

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

private theorem ownSlice_to_bytes (sl : GoSlice) (bs : List w8) (hne : bs ≠ []) :
    (sl ↦* bs : IProp GF) ⊢ bytesPointsto (sliceIndexRef w8 (sint.Z (W64 0)) sl) (DFrac.own 1) bs := by
  rw [ownSlice_unseal]; unfold ownSliceDef
  iintro (%Hnil | ⟨Harr, %Hlen⟩)
  · exact absurd Hnil.2 hne
  · simp only [sliceIndexRef, show sint.Z (W64 0) = 0 from rfl, go.arrayIndexRef_0]
    icases (typedPointsto_byte_array sl.ptr (sint.Z sl.len) (array.mk (sint.Z sl.len) bs) (DFrac.own 1) hne).1 $$ Harr with ⟨_, Hbs⟩
    iexact Hbs

theorem github_com.mit_pdos.perennial.goose.testdata.examples.semantics.testUnsafeString.wp_proof :
    github_com.mit_pdos.perennial.goose.testdata.examples.semantics.testUnsafeString.spec
      (GF := GF) (hG := hG) := by
  intro Φ
  iintro HΦ
  wp_func_call; wp_call
  wp_auto
  wp_apply wp_slice_literal (V := w8) [W8 65, W8 66, W8 67]
  isplitr
  · ipureintro; rfl
  iintro %b_ptr ⟨Hb, -⟩
  generalize hb : slice.mk b_ptr _ _ = b
  ihave %Hblen := ownSlice_len _ _ _ $$ Hb
  have hblen : sint.Z b.len = 3 := by simp only [List.length_cons, List.length_nil] at Hblen; word
  wp_auto
  rw [ite_eq_left (by rw [hblen]; decide)]
  wp_auto
  rw [show b.len = W64 3 by word]
  ihave Hb := ownSlice_to_bytes b [W8 65, W8 66, W8 67] (by decide) $$ Hb
  wp_apply (wp_unsafe_string (sliceIndexRef w8 (sint.Z (W64 0)) b) #(W64 3) [W8 65, W8 66, W8 67]
    (DFrac.own 1) (isPanic_intoVal _) (go.convert_int_to_int64 (W64 3))
    (fun h => absurd h (by decide))) $$ Hb with _
  wp_apply wp_slice_literal (V := w8) [W8 88, W8 89, W8 90]
  isplitr
  · ipureintro; rfl
  iintro %b2_ptr ⟨Hb2, -⟩
  generalize hb2 : slice.mk b2_ptr _ _ = b2
  ihave %Hb2len := ownSlice_len _ _ _ $$ Hb2
  have hb2len : sint.Z b2.len = 3 := by simp only [List.length_cons, List.length_nil] at Hb2len; word
  wp_auto
  rw [ite_eq_left (by rw [hb2len]; decide)]
  wp_auto
  ihave Hb2 := ownSlice_to_bytes b2 [W8 88, W8 89, W8 90] (by decide) $$ Hb2
  rw [show ([W8 88, W8 89, W8 90] : List w8) = [W8 88, W8 89] ++ [W8 90] from rfl]
  icases (bytesPointsto_app _ (DFrac.own 1) [W8 88, W8 89] [W8 90]).1 $$ Hb2 with ⟨Hb2_pre, _⟩
  wp_apply (wp_unsafe_string (sliceIndexRef w8 (sint.Z (W64 0)) b2) #(W8 2) [W8 88, W8 89]
    (DFrac.own 1) (isPanic_intoVal _) (go.convert_uint8_to_int64 (W8 2))
    (fun h => absurd h (by decide))) $$ Hb2_pre with _
  ihave Hnil : bytesPointsto (GF := GF) null (DFrac.own 1) [] $$ []
  · unfold bytesPointsto; itrivial
  wp_apply (wp_unsafe_string null #(W64 0) [] (DFrac.own 1)
    (isPanic_intoVal _) (go.convert_int_to_int64 (W64 0))
    (fun _ => by simp [null])) $$ Hnil with _
  iexact HΦ

end proof

end Perennial
