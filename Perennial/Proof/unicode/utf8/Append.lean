/-
`append` of bytes to a slice held at any fraction, with the way back at full ownership: what the proofs of `AppendRune`
and `appendRuneNonASCII` use.
-/
module

public import Perennial.Proof.unicode.utf8.Base

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : unicode.utf8.Assumptions]

/-- `wp_slice_append_dfrac` and `wp_slice_append_undo` in one: the old elements are held at any fraction, and at full
ownership the old slice and its capacity can be recovered. -/
theorem unicode.utf8.wp_append_bytes (sl : GoSlice) (vs : List w8) (dq_s : DFrac) (sl2 : GoSlice) (vs' : List w8)
    (dq : DFrac) :
    {{ (sl ↦*{dq_s} vs ∗ ownSliceCap w8 sl (DFrac.own 1) ∗ sl2 ↦*{dq} vs' ∗ ⌜✓ dq_s⌝ : IProp GF) }}
      (App (App (Val #(functions go.append [go.GoType.SliceType go.byte])) (Val #sl)) (Val #sl2))
    {{ (s' : GoSlice), RET #s';
        s' ↦*{dq_s} (vs ++ vs') ∗ ownSliceCap w8 s' (DFrac.own 1) ∗
        (⌜dq_s = DFrac.own 1⌝ ∗ s' ↦* (vs ++ vs') ∗ ownSliceCap w8 s' (DFrac.own 1) -∗
          sl ↦* vs ∗ ownSliceCap w8 sl (DFrac.own 1)) }} := by
  by_cases h : dq_s = DFrac.own 1
  · subst h
    wp_start_folded as ⟨Hs, Hcap, Hs2, -⟩
    wp_apply wp_slice_append_undo (V := w8) (t := go.byte) sl vs sl2 vs' dq $$ [$Hs $Hcap $Hs2]
      as %s' ⟨Hs, Hcap, -, Hundo⟩
    iapply HΦ
    iframe Hs Hcap
    iintro ⟨-, Hs, Hcap⟩
    iapply Hundo
    iframe
  · wp_start_folded as ⟨Hs, Hcap, Hs2, %Hdq⟩
    wp_apply wp_slice_append_dfrac (V := w8) sl vs dq_s sl2 vs' dq $$ [Hs Hcap Hs2] as %s' ⟨Hs, Hcap, -⟩
    · iframe; ipureintro; exact Hdq
    iapply HΦ
    iframe Hs Hcap
    iintro ⟨%h', -⟩
    exact absurd h' h

end proof

end Perennial
