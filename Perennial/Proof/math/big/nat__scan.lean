/- The proof of `math/big.nat.scan`. -/
module

public import Perennial.Spec.math.big.nat__scan
public import Perennial.Proof.math.big.ScanMagnitude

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

theorem math.big.nat.scan.wp_proof
    (wp_maxPow : math.big.maxPow.spec (GF := GF) (hG := hG))
    (wp_pow : math.big.pow.spec (GF := GF) (hG := hG))
    (wp_mulAddWW : math.big.nat.mulAddWW.spec (GF := GF) (hG := hG))
    (wp_norm : math.big.nat.norm.spec (GF := GF) (hG := hG))
    (wp_rsh : math.big.nat.rsh.spec (GF := GF) (hG := hG)) :
    math.big.nat.scan.spec (GF := GF) (hG := hG) :=
  math.big.wp_scanMagnitude (allowed := math.big.ordinaryRadix) wp_maxPow wp_pow wp_mulAddWW
    wp_norm wp_rsh (fun _ ordinary packed => absurd ordinary packed)

end proof

end Perennial
