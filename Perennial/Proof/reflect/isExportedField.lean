/-
The proof of `reflect.isExportedField`.
-/
module

public import Perennial.Spec.reflect.isExportedField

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

theorem reflect.isExportedField.wp_proof :
    reflect.isExportedField.spec (GF := GF) (hG := hG) := by
  intro name b h
  cases name with
  | nil => cases h
  | cons c name =>
    have h : (if uint.Z c < 128 then some (decide (65 ≤ uint.Z c ∧ uint.Z c ≤ 90)) else none) =
        some b := h
    split at h
    · rename_i hc
      cases h
      wp_start
      wp_auto
      have h1 : ¬ uint.Z (W8 128) ≤ uint.Z c := by
        rw [show uint.Z (W8 128) = 128 by decide]; omega
      simp only [h1, decide_false]
      wp_auto
      have h2 : uint.Z (W8 65) = 65 := by decide
      have h3 : uint.Z (W8 90) = 90 := by decide
      rw [h2]
      by_cases h4 : 65 ≤ uint.Z c
      · simp only [h4, decide_true, true_and]
        wp_auto
        rw [h3]
        iapply HΦ
        itrivial
      · simp only [h4, decide_false, false_and]
        wp_auto
        iapply HΦ
        itrivial
    · cases h

end proof

end Perennial
