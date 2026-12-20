/-
The proof of `math/big.makeAcc`.
-/
module

public import Perennial.Spec.math.big.makeAcc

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

theorem math.big.makeAcc.wp_proof :
    math.big.makeAcc.spec (GF := GF) (hG := hG) := by
  intro above
  wp_start as HT
  cases above <;> simp only [math.big.Above,math.big.Below, Bool.false_eq_true,↓reduceIte] <;>
    wp_auto <;> iapply HΦ <;> iexact HT

end proof

end Perennial
