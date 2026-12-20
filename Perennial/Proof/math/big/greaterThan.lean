/-
The proof of `math/big.greaterThan`.
-/
module

public import Perennial.Spec.math.big.greaterThan

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : math.big.Assumptions]

theorem math.big.greaterThan.wp_proof :
    math.big.greaterThan.spec (GF := GF) (hG := hG) := fun a b c d => by
  wp_start
  wp_auto
  wp_if_destruct <;> try wp_if_destruct
  · rw [decide_eq_true (by word)]; iapply HΦ; itrivial
  · rw [show decide (uint.Z a * 2 ^ 64 + uint.Z b > uint.Z c * 2 ^ 64 + uint.Z d) = decide (uint.Z d < uint.Z b) by simp [Hif, gt_iff_lt]]
    iapply HΦ; itrivial
  rw [decide_eq_false (by word)]
  iapply HΦ; itrivial

end proof

end Perennial
