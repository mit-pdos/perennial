/- The proof of `math/big.Int.ModInverse`. -/
module

public import Perennial.Spec.math.big.Int__ModInverse
public import Perennial.Spec.math.big.Int__GCD
public import Perennial.Spec.math.big.Int__QuoRem
public import Perennial.Spec.math.big.Int__Set
public import Perennial.Spec.math.big.nat__cmp
public import Perennial.Spec.math.big.alias
public import Perennial.Spec.math.big.Int__Neg
public import Perennial.Spec.math.big.Int__Add
public import Perennial.Spec.math.big.Int__Sub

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

theorem math.big.Int.ModInverse.wp_proof
    (wp_GCD : math.big.Int.GCD.spec (GF := GF) (hG := hG))
    (wp_QuoRem : math.big.Int.QuoRem.spec (GF := GF) (hG := hG))
    (wp_Set : math.big.Int.Set.spec (GF := GF) (hG := hG))
    (wp_cmp : math.big.nat.cmp.spec (GF := GF) (hG := hG))
    (wp_alias : math.big.alias.spec (GF := GF) (hG := hG))
    (wp_Neg : math.big.Int.Neg.spec (GF := GF) (hG := hG))
    (wp_Add : math.big.Int.Add.spec (GF := GF) (hG := hG))
    (wp_Sub : math.big.Int.Sub.spec (GF := GF) (hG := hG)) :
    math.big.Int.ModInverse.spec (GF := GF) (hG := hG) :=
  fun source p l m z g n hn fg =>
    math.big.wp_modInverseFor (P := fun _ => True)
      (fun src p x y l m z u v a b fy fz _ => wp_GCD src p x y l m z u v a b fy fz)
      (math.big.signedQuoRem.unrestricted wp_QuoRem) wp_Set wp_cmp wp_alias wp_Neg wp_Add wp_Sub
      source p l m z g n hn fg trivial

end proof

end Perennial
