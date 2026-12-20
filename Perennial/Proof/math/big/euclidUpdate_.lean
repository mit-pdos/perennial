/- The proof of `math/big.euclidUpdate`. -/
module

public import Perennial.Spec.math.big.euclidUpdate_
public import Perennial.Spec.math.big.nat__div
public import Perennial.Spec.math.big.Int__Mul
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

theorem math.big.euclidUpdate.wp_proof
    (wp_div : math.big.nat.div.spec (GF := GF) (hG := hG))
    (wp_Mul : math.big.Int.Mul.spec (GF := GF) (hG := hG))
    (wp_Sub : math.big.Int.Sub.spec (GF := GF) (hG := hG)) :
    math.big.euclidUpdate.spec (GF := GF) (hG := hG) :=
  math.big.wp_euclidUpdateFor (P := fun _ => True)
    (math.big.wp_quoRem_readyFor (P := fun _ => True) (math.big.magnitudeDiv.unrestricted wp_div))
    (fun p q r x y _ _ => wp_Mul p q r x y) wp_Sub

end proof

end Perennial
