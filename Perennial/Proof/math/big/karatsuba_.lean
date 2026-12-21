/- The proof of `math/big.karatsuba`. -/
module

public import Perennial.Spec.math.big.karatsuba_
public import Perennial.Proof.math.big.OwnedProduct
public import Perennial.Proof.math.big.RecursiveProduct
public import Perennial.Proof.math.big.TrialProduct
public import Perennial.Spec.math.big.nat__cmp
public import Perennial.Spec.math.big.nat__make
public import Perennial.Spec.math.big.subVV
public import Perennial.Spec.math.big.subVW
public import Perennial.Spec.math.big.nat__norm
public import Perennial.Spec.math.big.stack__save
public import Perennial.Spec.math.big.stack__nat
public import Perennial.Spec.math.big.stack__restore
public import Perennial.Spec.math.big.nat__add
public import Perennial.Spec.math.big.nat__sub
public import Perennial.Spec.math.big.addTo
public import Perennial.Spec.math.big.alias
public import Perennial.Spec.math.big.basicMul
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

theorem math.big.karatsuba.wp_proof
    (wp_mulAddVWW : math.big.mulAddVWW.spec (GF := GF) (hG := hG))
    (wp_basicMul : math.big.basicMul.spec (GF := GF) (hG := hG))
    (wp_alias : math.big.alias.spec (GF := GF) (hG := hG))
    (wp_addTo : math.big.addTo.spec (GF := GF) (hG := hG))
    (wp_sub : math.big.nat.sub.spec (GF := GF) (hG := hG))
    (wp_add : math.big.nat.add.spec (GF := GF) (hG := hG))
    (wp_restore : math.big.stack.restore.spec (GF := GF) (hG := hG))
    (wp_nat : math.big.stack.nat.spec (GF := GF) (hG := hG))
    (wp_save : math.big.stack.save.spec (GF := GF) (hG := hG))
    (wp_norm : math.big.nat.norm.spec (GF := GF) (hG := hG))
    (wp_subVW : math.big.subVW.spec (GF := GF) (hG := hG))
    (wp_subVV : math.big.subVV.spec (GF := GF) (hG := hG))
    (wp_make : math.big.nat.make.spec (GF := GF) (hG := hG))
    (wp_cmp : math.big.nat.cmp.spec (GF := GF) (hG := hG)) :
    math.big.karatsuba.spec (GF := GF) (hG := hG) := by
  have step := math.big.wp_karatsuba_step wp_cmp wp_make wp_subVV wp_subVW wp_norm
    wp_save wp_nat wp_restore wp_add wp_sub wp_addTo
  exact math.big.equalProduct_all step (math.big.fixedMul_all step wp_alias wp_make wp_mulAddVWW
    wp_norm wp_basicMul wp_save wp_restore wp_nat wp_addTo)

end proof

end Perennial
