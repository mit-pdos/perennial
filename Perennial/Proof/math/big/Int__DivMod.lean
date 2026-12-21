/- The proof of `math/big.Int.DivMod`. -/
module

public import Perennial.Spec.math.big.Int__DivMod
public import Perennial.Proof.math.big.EuclideanPair
public import Perennial.Spec.math.big.Int__QuoRem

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

theorem math.big.Int.DivMod.wp_proof
    (wp_QuoRem : math.big.Int.QuoRem.spec (GF := GF) (hG := hG))
    (wp_alias : math.big.alias.spec (GF := GF) (hG := hG))
    (wp_Set : math.big.Int.Set.spec (GF := GF) (hG := hG))
    (wp_Add : math.big.Int.Add.spec (GF := GF) (hG := hG))
    (wp_Sub : math.big.Int.Sub.spec (GF := GF) (hG := hG))
    (wp_cmp : math.big.nat.cmp.spec (GF := GF) (hG := hG))
    (wp_add : math.big.nat.add.spec (GF := GF) (hG := hG))
    (wp_sub : math.big.nat.sub.spec (GF := GF) (hG := hG)) :
    math.big.Int.DivMod.spec (GF := GF) (hG := hG) :=
  math.big.wp_euclideanPair wp_QuoRem wp_alias wp_Set wp_Add wp_Sub wp_cmp wp_add wp_sub

end proof

end Perennial
