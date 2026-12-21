/-
The proof of `math/big.mulWW`.
-/
module

public import Perennial.Spec.math.big.mulWW
public import Perennial.Spec.math.bits.Mul
public import Perennial.Proof.math.big.Product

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

theorem math.big.mulWW.wp_proof
    (wp_Mul : math.bits.Mul.spec (GF := GF) (hG := hG)) :
    math.big.mulWW.spec (GF := GF) (hG := hG) := fun x y => by
  wp_start
  wp_auto
  wp_apply wp_Mul x y
  iapply HΦ
  ipureintro
  exact split_product x y

end proof

end Perennial
