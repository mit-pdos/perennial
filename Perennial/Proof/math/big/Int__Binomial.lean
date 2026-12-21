/- The proof of `math/big.Int.Binomial`. -/
module

public import Perennial.Spec.math.big.Int__Binomial
public import Perennial.Proof.math.big.IntegerBinomial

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

theorem math.big.Int.Binomial.wp_proof
    (wp_Mul : math.big.Int.Mul.spec (GF := GF) (hG := hG))
    (wp_Quo : math.big.Int.Quo.spec (GF := GF) (hG := hG))
    (wp_set : math.big.nat.set.spec (GF := GF) (hG := hG))
    (wp_cmp : math.big.nat.cmp.spec (GF := GF) (hG := hG))
    (wp_add : math.big.nat.add.spec (GF := GF) (hG := hG))
    (wp_sub : math.big.nat.sub.spec (GF := GF) (hG := hG))
    (wp_Sub : math.big.Int.Sub.spec (GF := GF) (hG := hG))
    (wp_Cmp : math.big.Int.Cmp.spec (GF := GF) (hG := hG))
    (wp_SetInt64 : math.big.Int.SetInt64.spec (GF := GF) (hG := hG)) :
    math.big.Int.Binomial.spec (GF := GF) (hG := hG) :=
  math.big.wp_binomial wp_Mul wp_Quo wp_set wp_cmp wp_add wp_sub wp_Sub wp_Cmp wp_SetInt64

end proof

end Perennial
