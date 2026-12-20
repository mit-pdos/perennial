/- The proof of `math/big.Int.Mod`. -/
module

public import Perennial.Spec.math.big.Int__Mod
public import Perennial.Proof.math.big.EuclideanModulus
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

theorem math.big.Int.Mod.wp_proof
    (wp_QuoRem : math.big.Int.QuoRem.spec (GF := GF) (hG := hG))
    (wp_alias : math.big.alias.spec (GF := GF) (hG := hG))
    (wp_Set : math.big.Int.Set.spec (GF := GF) (hG := hG))
    (wp_Add : math.big.Int.Add.spec (GF := GF) (hG := hG))
    (wp_Sub : math.big.Int.Sub.spec (GF := GF) (hG := hG)) :
    math.big.Int.Mod.spec (GF := GF) (hG := hG) :=
  math.big.wp_euclideanMod wp_QuoRem wp_alias wp_Set wp_Add wp_Sub

end proof

end Perennial
