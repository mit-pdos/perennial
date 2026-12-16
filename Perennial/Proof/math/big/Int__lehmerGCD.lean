/- The proof of `math/big.Int.lehmerGCD`. -/
module

public import Perennial.Spec.math.big.Int__lehmerGCD
public import Perennial.Spec.math.big.Int__Mul
public import Perennial.Spec.math.big.Int__QuoRem
public import Perennial.Spec.math.big.Int__Set
public import Perennial.Spec.math.big.Int__Abs
public import Perennial.Spec.math.big.Int__SetInt64
public import Perennial.Spec.math.big.nat__cmp
public import Perennial.Spec.math.big.nat__add
public import Perennial.Spec.math.big.nat__sub
public import Perennial.Spec.math.big.mulW
public import Perennial.Spec.math.big.lehmerSimulate
public import Perennial.Spec.math.big.lehmerUpdate
public import Perennial.Spec.math.big.euclidUpdate_
public import Perennial.Spec.math.big.nat__set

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

theorem math.big.Int.lehmerGCD.wp_proof
    (wp_Mul : math.big.Int.Mul.spec (GF := GF) (hG := hG))
    (wp_QuoRem : math.big.Int.QuoRem.spec (GF := GF) (hG := hG))
    (wp_Set : math.big.Int.Set.spec (GF := GF) (hG := hG))
    (wp_Abs : math.big.Int.Abs.spec (GF := GF) (hG := hG))
    (wp_SetInt64 : math.big.Int.SetInt64.spec (GF := GF) (hG := hG))
    (wp_cmp : math.big.nat.cmp.spec (GF := GF) (hG := hG))
    (wp_add : math.big.nat.add.spec (GF := GF) (hG := hG))
    (wp_sub : math.big.nat.sub.spec (GF := GF) (hG := hG))
    (wp_mulW : math.big.mulW.spec (GF := GF) (hG := hG))
    (wp_lehmerSimulate : math.big.lehmerSimulate.spec (GF := GF) (hG := hG))
    (wp_lehmerUpdate : math.big.lehmerUpdate.spec (GF := GF) (hG := hG))
    (wp_euclidUpdate : math.big.euclidUpdate.spec (GF := GF) (hG := hG))
    (wp_set : math.big.nat.set.spec (GF := GF) (hG := hG)) :
    math.big.Int.lehmerGCD.spec (GF := GF) (hG := hG) :=
  math.big.wp_lehmerGCDFor (P := fun _ => True)
    (by simp) (fun p q r x y _ _ => wp_Mul p q r x y)
    (math.big.signedQuoRem.unrestricted wp_QuoRem) wp_Set wp_Abs wp_SetInt64 wp_cmp wp_add wp_sub
    wp_mulW wp_lehmerSimulate
    wp_lehmerUpdate wp_euclidUpdate wp_set

end proof

end Perennial
