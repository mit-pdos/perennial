/- The proof of `math/big.Int.GCD`. -/
module

public import Perennial.Spec.math.big.Int__GCD
public import Perennial.Spec.math.big.Int__lehmerGCD
public import Perennial.Spec.math.big.Int__Set
public import Perennial.Spec.math.big.Int__SetUint64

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

theorem math.big.Int.GCD.wp_proof
    (wp_lehmerGCD : math.big.Int.lehmerGCD.spec (GF := GF) (hG := hG))
    (wp_Set : math.big.Int.Set.spec (GF := GF) (hG := hG))
    (wp_SetUint64 : math.big.Int.SetUint64.spec (GF := GF) (hG := hG)) :
    math.big.Int.GCD.spec (GF := GF) (hG := hG) :=
  fun src p x y l m z u v a b fy fz =>
    math.big.wp_integerGCDFor (P := fun _ => True) wp_lehmerGCD wp_Set wp_SetUint64
      src p x y l m z u v a b fy fz trivial

end proof

end Perennial
