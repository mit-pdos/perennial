/- The proof of `math/big.nat.expNNWindowed`. -/
module

public import Perennial.Spec.math.big.nat__expNNWindowed
public import Perennial.Proof.math.big.TrialProduct
public import Perennial.Spec.math.big.alias
public import Perennial.Spec.math.big.nat__make
public import Perennial.Spec.math.big.nat__norm
public import Perennial.Spec.math.big.nat__mulAddWW
public import Perennial.Spec.math.big.basicMul
public import Perennial.Spec.math.big.getStack
public import Perennial.Spec.math.big.stack__free
public import Perennial.Spec.math.big.stack__save
public import Perennial.Spec.math.big.stack__restore
public import Perennial.Spec.math.big.stack__nat
public import Perennial.Spec.math.big.addTo
public import Perennial.Spec.math.big.mulWW
public import Perennial.Spec.math.big.basicSqr
public import Perennial.Spec.math.big.nat__setWord
public import Perennial.Spec.math.big.nat__set
public import Perennial.Spec.math.big.nat__trunc
public import Perennial.Spec.math.big.karatsuba_
public import Perennial.Spec.math.big.karatsubaSqr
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

theorem math.big.nat.expNNWindowed.wp_proof
    (wp_mulAddVWW : math.big.mulAddVWW.spec (GF := GF) (hG := hG))
    (wp_karatsubaSqr : math.big.karatsubaSqr.spec (GF := GF) (hG := hG))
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
    (wp_addTo : math.big.addTo.spec (GF := GF) (hG := hG))
    (wp_mulWW : math.big.mulWW.spec (GF := GF) (hG := hG))
    (wp_basicSqr : math.big.basicSqr.spec (GF := GF) (hG := hG))
    (wp_setWord : math.big.nat.setWord.spec (GF := GF) (hG := hG))
    (wp_set : math.big.nat.set.spec (GF := GF) (hG := hG))
    (wp_trunc : math.big.nat.trunc.spec (GF := GF) (hG := hG)) :
    math.big.nat.expNNWindowed.spec (GF := GF) (hG := hG) := by
  have fixed := math.big.fixedMul_all (fun N _ => wp_karatsuba (N+1)) wp_alias wp_make wp_mulAddVWW
    wp_norm wp_basicMul wp_save wp_restore wp_nat wp_addTo
  exact math.big.wp_windowedPower (P := fun _ => True)
    (by simp)
    (math.big.wp_stackProduct (P := fun _ => True)
      (fun _ _ _ _ => ⟨fixed,wp_karatsuba⟩)
      wp_alias wp_make wp_norm wp_mulAddWW wp_basicMul wp_getStack wp_free wp_save wp_restore
      wp_nat wp_addTo)
    (math.big.wp_stackSquare (P := fun _ => True)
      (fun _ _ _ _ => wp_karatsubaSqr)
      wp_alias wp_make wp_norm wp_mulWW wp_basicMul wp_basicSqr wp_getStack wp_free)
    wp_setWord wp_set wp_trunc wp_norm wp_save wp_nat wp_restore

end proof

end Perennial
