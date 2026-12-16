/- The proof of `math/big.Int.exp`. -/
module

public import Perennial.Spec.math.big.Int__exp_
public import Perennial.Spec.math.big.nat__expNN
public import Perennial.Spec.math.big.Int__ModInverse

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

theorem math.big.Int.exp.wp_proof
    (wp_expNN : math.big.nat.expNN.spec (GF := GF) (hG := hG))
    (wp_ModInverse : math.big.Int.ModInverse.spec (GF := GF) (hG := hG))
    (wp_SetInt64 : math.big.Int.SetInt64.spec (GF := GF) (hG := hG))
    (wp_sub : math.big.nat.sub.spec (GF := GF) (hG := hG))
    (wp_alias : math.big.alias.spec (GF := GF) (hG := hG)) :
    math.big.Int.exp.spec (GF := GF) (hG := hG) :=
  fun p q l m z x y n slow =>
    math.big.wp_signedPowerFor (P := fun _ => True) (by simp) wp_expNN
      (fun src p l m z g n hn fg _ => wp_ModInverse src p l m z g n hn fg)
      wp_SetInt64 wp_sub wp_alias p q l m z x y n slow (math.big.PowerBound.unrestricted x y n)

end proof

end Perennial
