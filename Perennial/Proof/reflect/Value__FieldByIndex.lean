/-
The proof of `reflect.Value.FieldByIndex`.
-/
module

public import Perennial.Spec.reflect.Value__FieldByIndex
public import Perennial.Spec.reflect.Value__Field

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : reflect.Assumptions]

theorem reflect.Value.FieldByIndex.wp_proof
    (wp_Field : reflect.Value.Field.spec (GF := GF) (hG := hG)) :
    reflect.Value.FieldByIndex.spec (GF := GF) (hG := hG) := by
  intro S fs _ _ V _ _ fd _ k ex v q i s dq htyp hptr hk h128 hq hfs hi hfd hblank hex hseen hkind
  wp_start as Hs
  wp_auto
  ihave %Hlen := ownSlice_len _ _ _ $$ Hs
  have hl : s.len = W64 1 := by
    have h := Hlen.1
    simp only [List.length_cons, List.length_nil] at h
    word
  simp only [hl, _root_.decide_true]
  wp_auto
  have hb : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z s.len := by rw [hl]; word
  rw [if_pos hb]
  wp_apply wp_load_slice_index s (sint.Z (W64 0)) [i] dq i hb.1 $$ [Hs] as Hs
  · iframe; ipureintro; rfl
  wp_apply wp_Field (V := V) fd k ex v q i htyp hptr hk h128 hq hfs hi hfd hblank hex hseen hkind
  iapply HΦ
  iexact Hs

end proof

end Perennial
