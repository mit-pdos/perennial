/- The proof of `math/big.nat.expNNMontgomery`. -/
module

public import Perennial.Spec.math.big.nat__expNNMontgomery
public import Perennial.Spec.math.big.nat__div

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

theorem math.big.nat.expNNMontgomery.wp_proof
    (wp_div : math.big.nat.div.spec (GF := GF) (hG := hG))
    (wp_make : math.big.nat.make.spec (GF := GF) (hG := hG))
    (wp_setWord : math.big.nat.setWord.spec (GF := GF) (hG := hG))
    (wp_lsh : math.big.nat.lsh.spec (GF := GF) (hG := hG))
    (wp_montgomery : math.big.nat.montgomery.spec (GF := GF) (hG := hG))
    (wp_cmp : math.big.nat.cmp.spec (GF := GF) (hG := hG))
    (wp_sub : math.big.nat.sub.spec (GF := GF) (hG := hG))
    (wp_norm : math.big.nat.norm.spec (GF := GF) (hG := hG)) :
    math.big.nat.expNNMontgomery.spec (GF := GF) (hG := hG) :=
  math.big.wp_montgomeryPower
    wp_div wp_make wp_setWord wp_lsh wp_montgomery wp_cmp wp_sub wp_norm

end proof

end Perennial
