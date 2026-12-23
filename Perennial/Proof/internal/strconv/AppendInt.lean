/-
The proof of `internal.strconv.AppendInt`.
-/
module

public import Perennial.Spec.internal.strconv.AppendInt
public import Perennial.Spec.internal.strconv.AppendUint

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : internal.strconv.Assumptions]

theorem internal.strconv.AppendInt.wp_proof
    (wp_AppendUint : internal.strconv.AppendUint.spec (GF := GF) (hG := hG)) :
    internal.strconv.AppendInt.spec (GF := GF) (hG := hG) := by
  intro dst bs i base hb1 hb2
  wp_start as ⟨Hd, Hcap⟩
  wp_auto
  have h0 : sint.Z (W64 0) = 0 := rfl
  wp_if_destruct
  · wp_apply (wp_slice_literal (l := [W8 45])); isplitr; (· ipureintro; rfl); iintro %sl ⟨Hsl, -⟩
    wp_auto
    wp_apply wp_slice_append_undo (V := w8) _ _ _ _ _ $$ [$Hd $Hcap $Hsl] as %d1 ⟨Hd, Hcap, -, Hundo1⟩
    wp_apply wp_AppendUint _ _ _ _ hb1 hb2 $$ [$Hd $Hcap] as %d' ⟨Hd, Hcap, Hundo⟩
    unfold internal.strconv.fmtInt
    rw [ite_eq_left (by omega)]
    iapply HΦ
    rw [List.append_assoc]
    iframe
    iintro H
    iapply Hundo1
    iapply Hundo $$ H
  · wp_apply wp_AppendUint _ _ _ _ hb1 hb2 $$ [$Hd $Hcap] as %d' ⟨Hd, Hcap, Hundo⟩
    unfold internal.strconv.fmtInt
    rw [ite_eq_right (by omega)]
    iapply HΦ
    iframe

end proof

end Perennial
