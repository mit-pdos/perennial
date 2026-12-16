/- The proof of `math/big.nat.sqr`. -/
module

public import Perennial.Spec.math.big.nat__sqr
public import Perennial.Proof.math.big.OwnedSquare
public import Perennial.Spec.math.big.karatsubaSqr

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

theorem math.big.nat.sqr.wp_proof
    (wp_karatsubaSqr : math.big.karatsubaSqr.spec (GF := GF) (hG := hG))
    (wp_alias : math.big.alias.spec (GF := GF) (hG := hG))
    (wp_make : math.big.nat.make.spec (GF := GF) (hG := hG))
    (wp_norm : math.big.nat.norm.spec (GF := GF) (hG := hG))
    (wp_mulWW : math.big.mulWW.spec (GF := GF) (hG := hG))
    (wp_basicMul : math.big.basicMul.spec (GF := GF) (hG := hG))
    (wp_basicSqr : math.big.basicSqr.spec (GF := GF) (hG := hG))
    (wp_getStack : math.big.getStack.spec (GF := GF) (hG := hG))
    (wp_free : math.big.stack.free.spec (GF := GF) (hG := hG)) :
    math.big.nat.sqr.spec (GF := GF) (hG := hG) :=
  math.big.wp_magnitudeSqr wp_karatsubaSqr wp_alias wp_make wp_norm wp_mulWW wp_basicMul
    wp_basicSqr wp_getStack wp_free

end proof

end Perennial
