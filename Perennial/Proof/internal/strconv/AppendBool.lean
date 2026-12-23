/-
The proof of `internal.strconv.AppendBool`.
-/
module

public import Perennial.Spec.internal.strconv.AppendBool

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

theorem internal.strconv.AppendBool.wp_proof :
    internal.strconv.AppendBool.spec (GF := GF) (hG := hG) := by
  intro dst bs b
  wp_start as ⟨Hd, Hcap⟩
  wp_auto
  cases b
  · wp_auto
    wp_apply wp_string_to_bytes as %sl ⟨Hsl, -⟩
    wp_apply wp_slice_append_undo (V := w8) _ _ _ _ _ $$ [$Hd $Hcap $Hsl] as %d' ⟨Hd', Hcap', -, Hundo⟩
    iapply HΦ
    iframe
  · wp_auto
    wp_apply wp_string_to_bytes as %sl ⟨Hsl, -⟩
    wp_apply wp_slice_append_undo (V := w8) _ _ _ _ _ $$ [$Hd $Hcap $Hsl] as %d' ⟨Hd', Hcap', -, Hundo⟩
    iapply HΦ
    iframe

end proof

end Perennial
