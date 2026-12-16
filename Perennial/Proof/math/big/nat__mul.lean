/- The proof of `math/big.nat.mul`. -/
module

public import Perennial.Spec.math.big.nat__mul
public import Perennial.Proof.math.big.OwnedProduct
public import Perennial.Proof.math.big.TrialProduct
public import Perennial.Spec.math.big.karatsuba_
public import Perennial.Spec.math.big.mulAddVWW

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

theorem math.big.nat.mul.wp_proof
    (wp_mulAddVWW : math.big.mulAddVWW.spec (GF := GF) (hG := hG))
    (wp_karatsuba : math.big.karatsuba.spec (GF := GF) (hG := hG))
    (wp_alias : math.big.alias.spec (GF := GF) (hG := hG))
    (wp_make : math.big.nat.make.spec (GF := GF) (hG := hG))
    (wp_norm : math.big.nat.norm.spec (GF := GF) (hG := hG))
    (wp_mulAddWW : math.big.nat.mulAddWW.spec (GF := GF) (hG := hG))
    (wp_basicMul : math.big.basicMul.spec (GF := GF) (hG := hG))
    (wp_getStack : math.big.getStack.spec (GF := GF) (hG := hG))
    (wp_free : math.big.stack.free.spec (GF := GF) (hG := hG))
    (wp_save : math.big.stack.save.spec (GF := GF) (hG := hG))
    (wp_restore : math.big.stack.restore.spec (GF := GF) (hG := hG))
    (wp_nat : math.big.stack.nat.spec (GF := GF) (hG := hG))
    (wp_addTo : math.big.addTo.spec (GF := GF) (hG := hG)) :
    math.big.nat.mul.spec (GF := GF) (hG := hG) := by
  have fixed := math.big.fixedMul_all (fun N _ => wp_karatsuba (N+1)) wp_alias wp_make wp_mulAddVWW
    wp_norm wp_basicMul wp_save wp_restore wp_nat wp_addTo
  exact math.big.wp_magnitudeMul fixed wp_karatsuba wp_alias wp_make wp_norm wp_mulAddWW
    wp_basicMul wp_getStack wp_free wp_save wp_restore wp_nat wp_addTo

end proof

end Perennial
