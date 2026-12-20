/- The proof of `math/big.nat.divRecursive`. -/
module

public import Perennial.Spec.math.big.nat__divRecursive
public import Perennial.Proof.math.big.TrialProduct
public import Perennial.Spec.math.big.karatsuba_
public import Perennial.Spec.math.big.alias
public import Perennial.Spec.math.big.nat__make
public import Perennial.Spec.math.big.mulAddVWW
public import Perennial.Spec.math.big.nat__norm
public import Perennial.Spec.math.big.basicMul
public import Perennial.Spec.math.big.stack__save
public import Perennial.Spec.math.big.stack__restore
public import Perennial.Spec.math.big.stack__nat
public import Perennial.Spec.math.big.addTo
public import Perennial.Spec.math.big.nat__cmp
public import Perennial.Spec.math.big.subVW
public import Perennial.Spec.math.big.subVV
public import Perennial.Spec.math.big.nat__divBasic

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

theorem math.big.nat.divRecursive.wp_proof
    (wp_divBasic : math.big.nat.divBasic.spec (GF := GF) (hG := hG))
    (wp_subVV : math.big.subVV.spec (GF := GF) (hG := hG))
    (wp_subVW : math.big.subVW.spec (GF := GF) (hG := hG))
    (wp_cmp : math.big.nat.cmp.spec (GF := GF) (hG := hG))
    (wp_addTo : math.big.addTo.spec (GF := GF) (hG := hG))
    (wp_nat : math.big.stack.nat.spec (GF := GF) (hG := hG))
    (wp_restore : math.big.stack.restore.spec (GF := GF) (hG := hG))
    (wp_save : math.big.stack.save.spec (GF := GF) (hG := hG))
    (wp_basicMul : math.big.basicMul.spec (GF := GF) (hG := hG))
    (wp_norm : math.big.nat.norm.spec (GF := GF) (hG := hG))
    (wp_mulAddVWW : math.big.mulAddVWW.spec (GF := GF) (hG := hG))
    (wp_make : math.big.nat.make.spec (GF := GF) (hG := hG))
    (wp_alias : math.big.alias.spec (GF := GF) (hG := hG))
    (wp_karatsuba : math.big.karatsuba.spec (GF := GF) (hG := hG)) :
    math.big.nat.divRecursive.spec (GF := GF) (hG := hG) := by
  have fixed := math.big.fixedMul_all (fun N _ => wp_karatsuba (N+1)) wp_alias wp_make wp_mulAddVWW
    wp_norm wp_basicMul wp_save wp_restore wp_nat wp_addTo
  exact math.big.wp_divRecursive_of_fixed fixed wp_norm wp_cmp wp_save wp_restore wp_nat
    wp_subVW wp_subVV wp_addTo wp_divBasic

end proof

end Perennial
