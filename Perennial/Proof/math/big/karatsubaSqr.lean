/- The proof of `math/big.karatsubaSqr`. -/
module

public import Perennial.Spec.math.big.karatsubaSqr
public import Perennial.Proof.math.big.OwnedSquare
public import Perennial.Proof.math.big.RecursiveSquare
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
public import Perennial.Spec.math.big.mulWW
public import Perennial.Spec.math.big.basicSqr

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

theorem math.big.karatsubaSqr.wp_proof
    (wp_basicSqr : math.big.basicSqr.spec (GF := GF) (hG := hG))
    (wp_mulWW : math.big.mulWW.spec (GF := GF) (hG := hG))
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
    math.big.karatsubaSqr.spec (GF := GF) (hG := hG) := by
  have step := math.big.wp_karatsubaSqr_step wp_cmp wp_make wp_subVV wp_subVW wp_norm
    wp_save wp_nat wp_restore wp_add wp_sub wp_addTo
  exact math.big.equalSquare_all step (math.big.fixedSquare_all step wp_alias wp_make wp_norm
    wp_mulWW wp_basicMul wp_basicSqr)

end proof

end Perennial
