/-
The proof of `strings.Reader.UnreadByte`.
-/
module

public import Perennial.Spec.strings.Reader__UnreadByte

public import Perennial.Spec.errors.New

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : strings.Assumptions]

theorem strings.Reader.UnreadByte.wp_proof
    (newError : errors.New.spec (GF := GF) (hG := hG)) :
    strings.Reader.UnreadByte.spec (GF := GF) (hG := hG) := by
  intro r s i prev
  wp_start as Hr
  wp_auto
  wp_if_destruct
  · wp_apply newError as %e ⟨-,-⟩
    iapply HΦ; rw [ite_eq_left (by word)]
    iframe; ipureintro; intro h; cases h
  iapply HΦ; rw [ite_eq_right (by word)]
  iframe; ipureintro; rfl

end proof

end Perennial
