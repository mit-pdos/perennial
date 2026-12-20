/- The proof of `math/big.nat.rem`. -/
module

public import Perennial.Spec.math.big.nat__rem
public import Perennial.Spec.math.big.nat__divLarge
public import Perennial.Spec.math.big.nat__divW
public import Perennial.Spec.math.big.nat__setWord
public import Perennial.Spec.math.big.nat__set
public import Perennial.Spec.math.big.nat__cmp
public import Perennial.Spec.math.big.getStack
public import Perennial.Spec.math.big.stack__free
public import Perennial.Spec.math.big.alias
public import Perennial.Spec.math.big.stack__save
public import Perennial.Spec.math.big.stack__nat
public import Perennial.Spec.math.big.stack__restore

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

theorem math.big.nat.rem.wp_proof
    (wp_divLarge : math.big.nat.divLarge.spec (GF := GF) (hG := hG))
    (wp_divW : math.big.nat.divW.spec (GF := GF) (hG := hG))
    (wp_setWord : math.big.nat.setWord.spec (GF := GF) (hG := hG))
    (wp_set : math.big.nat.set.spec (GF := GF) (hG := hG))
    (wp_cmp : math.big.nat.cmp.spec (GF := GF) (hG := hG))
    (wp_getStack : math.big.getStack.spec (GF := GF) (hG := hG))
    (wp_free : math.big.stack.free.spec (GF := GF) (hG := hG))
    (wp_alias : math.big.alias.spec (GF := GF) (hG := hG))
    (wp_save : math.big.stack.save.spec (GF := GF) (hG := hG))
    (wp_nat : math.big.stack.nat.spec (GF := GF) (hG := hG))
    (wp_restore : math.big.stack.restore.spec (GF := GF) (hG := hG)) :
    math.big.nat.rem.spec (GF := GF) (hG := hG) :=
  math.big.wp_magnitudeRem
    wp_divLarge wp_divW wp_setWord wp_set wp_cmp wp_getStack wp_free wp_alias wp_save wp_nat wp_restore

end proof

end Perennial
