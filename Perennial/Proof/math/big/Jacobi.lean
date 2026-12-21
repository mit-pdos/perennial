/- The proof of `math/big.Jacobi`. -/
module

public import Perennial.Spec.math.big.Jacobi
public import Perennial.Spec.math.big.Int__Mod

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

theorem math.big.Jacobi.wp_proof
    (wp_set : math.big.nat.set.spec (GF := GF) (hG := hG))
    (wp_Mod : math.big.Int.Mod.spec (GF := GF) (hG := hG))
    (wp_Set : math.big.Int.Set.spec (GF := GF) (hG := hG))
    (wp_cmp : math.big.nat.cmp.spec (GF := GF) (hG := hG))
    (wp_Rsh : math.big.Int.Rsh.spec (GF := GF) (hG := hG))
    (wp_trailingZeroBits : math.big.nat.trailingZeroBits.spec (GF := GF) (hG := hG)) :
    math.big.Jacobi.spec (GF := GF) (hG := hG) :=
  math.big.wp_jacobi wp_set wp_Mod wp_Set wp_cmp wp_Rsh wp_trailingZeroBits

end proof

end Perennial
