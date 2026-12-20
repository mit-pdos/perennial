/- The proof of `math/big.nat.expNN`. -/
module

public import Perennial.Spec.math.big.nat__expNN
public import Perennial.Proof.math.big.BinaryProducts
public import Perennial.Spec.math.big.nat__mul
public import Perennial.Spec.math.big.nat__sqr
public import Perennial.Spec.math.big.nat__div
public import Perennial.Spec.math.big.nat__rem
public import Perennial.Spec.math.big.nat__make
public import Perennial.Spec.math.big.nat__setWord
public import Perennial.Spec.math.big.nat__set
public import Perennial.Spec.math.big.nat__expNNMontgomery
public import Perennial.Spec.math.big.nat__norm
public import Perennial.Spec.math.big.nat__isPow2
public import Perennial.Spec.math.big.alias
public import Perennial.Spec.math.big.getStack
public import Perennial.Spec.math.big.stack__free
public import Perennial.Spec.math.big.nlz
public import Perennial.Spec.math.big.nat__modInverse
public import Perennial.Spec.math.big.nat__trailingZeroBits
public import Perennial.Spec.math.big.nat__lsh
public import Perennial.Spec.math.big.nat__rsh
public import Perennial.Spec.math.big.nat__subMod2N
public import Perennial.Spec.math.big.nat__trunc
public import Perennial.Spec.math.big.nat__add
public import Perennial.Spec.math.big.nat__expNNWindowed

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

theorem math.big.nat.expNN.wp_proof
    (wp_mul : math.big.nat.mul.spec (GF := GF) (hG := hG))
    (wp_sqr : math.big.nat.sqr.spec (GF := GF) (hG := hG))
    (wp_div : math.big.nat.div.spec (GF := GF) (hG := hG))
    (wp_rem : math.big.nat.rem.spec (GF := GF) (hG := hG))
    (wp_make : math.big.nat.make.spec (GF := GF) (hG := hG))
    (wp_setWord : math.big.nat.setWord.spec (GF := GF) (hG := hG))
    (wp_set : math.big.nat.set.spec (GF := GF) (hG := hG))
    (wp_expNNMontgomery : math.big.nat.expNNMontgomery.spec (GF := GF) (hG := hG))
    (wp_norm : math.big.nat.norm.spec (GF := GF) (hG := hG))
    (wp_isPow2 : math.big.nat.isPow2.spec (GF := GF) (hG := hG))
    (wp_alias : math.big.alias.spec (GF := GF) (hG := hG))
    (wp_getStack : math.big.getStack.spec (GF := GF) (hG := hG))
    (wp_free : math.big.stack.free.spec (GF := GF) (hG := hG))
    (wp_nlz : math.big.nlz.spec (GF := GF) (hG := hG))
    (wp_modInverse : math.big.nat.modInverse.spec (GF := GF) (hG := hG))
    (wp_trailingZeroBits : math.big.nat.trailingZeroBits.spec (GF := GF) (hG := hG))
    (wp_lsh : math.big.nat.lsh.spec (GF := GF) (hG := hG))
    (wp_rsh : math.big.nat.rsh.spec (GF := GF) (hG := hG))
    (wp_subMod2N : math.big.nat.subMod2N.spec (GF := GF) (hG := hG))
    (wp_trunc : math.big.nat.trunc.spec (GF := GF) (hG := hG))
    (wp_add : math.big.nat.add.spec (GF := GF) (hG := hG))
    (wp_expNNWindowed : math.big.nat.expNNWindowed.spec (GF := GF) (hG := hG)) :
    math.big.nat.expNN.spec (GF := GF) (hG := hG) :=
    fun p sn s x y m ws xs ys ms dx dy dm slow nx ny nm size =>
  math.big.wp_magnitudePowerFor (P := fun _ => True)
    (by simp)
    (math.big.binaryMul.of_mul wp_mul) (math.big.binarySqr.of_sqr wp_sqr)
    (math.big.magnitudeDiv.unrestricted wp_div)
    (fun p sn t x m ts xs ms dx dm nx nm ne _ => wp_rem p sn t x m ts xs ms dx dm nx nm ne)
    (math.big.wp_evenPowerFor (P := fun _ => True)
      (by simp) wp_modInverse (math.big.binaryMul.of_mul wp_mul)
      wp_trailingZeroBits wp_lsh wp_rsh wp_set wp_subMod2N wp_trunc wp_add)
    wp_expNNWindowed wp_make wp_setWord wp_set
    (fun p sn s x y m ws xs ys ms dx dy dm nx nm odd _ =>
      wp_expNNMontgomery p sn s x y m ws xs ys ms dx dy dm nx nm odd)
    wp_norm wp_isPow2
    wp_alias wp_getStack wp_free wp_nlz ((math.big.natValue ms).toNat+1)
    p sn s x y m ws xs ys ms dx dy dm slow nx ny nm (Nat.lt_succ_self _) size

end proof

end Perennial
