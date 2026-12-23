/-
The proof of `unicode/utf8.RuneStart`.
-/
module

public import Perennial.Spec.unicode.utf8.RuneStart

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

theorem unicode.utf8.and_192 (b : w8) : b &&& W8 192 = W8 128 ↔ unicode.utf8.isCont b := by
  have h : ∀ n : Nat, n < 256 → (W8 (n : Int) &&& W8 192 = W8 128 ↔ 128 ≤ n ∧ n ≤ 191) := by
    decide +kernel
  have := h b.toNat b.isLt
  rwa [show (W8 ((b.toNat : Nat) : Int)) = b by word] at this

theorem unicode.utf8.RuneStart.wp_proof : unicode.utf8.RuneStart.spec (GF := GF) (hG := hG) := by
  intro b
  wp_start
  wp_auto
  have e : (!decide (b &&& W8 192 = W8 128)) = decide (¬ unicode.utf8.isCont b) := by
    simp only [unicode.utf8.and_192, decide_not]
  rw [e]
  iapply HΦ
  itrivial

end proof

end Perennial
