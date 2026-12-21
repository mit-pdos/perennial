/- The proof of `math/big.nat.modInverse`. -/
module

public import Perennial.Spec.math.big.nat__modInverse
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

theorem math.big.nat.modInverse.wp_proof
    (wp_ModInverse : math.big.Int.ModInverse.spec (GF := GF) (hG := hG)) :
    math.big.nat.modInverse.spec (GF := GF) (hG := hG) :=
  math.big.wp_magnitudeInverseFor (P := fun _ => True)
    (fun src p l m z g n hn fg _ => wp_ModInverse src p l m z g n hn fg)

end proof

end Perennial
