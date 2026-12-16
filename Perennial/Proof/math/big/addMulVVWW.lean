/-
The proof of `math/big.addMulVVWW`.
-/
module

public import Perennial.Spec.math.big.addMulVVWW
public import Perennial.Spec.math.big.addMulVVWW_g
public import Perennial.Proof.math.big.Product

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

theorem math.big.addMulVVWW.wp_proof
    (wp_addMulVVWW_g : math.big.addMulVVWW_g.spec (GF := GF) (hG := hG)) :
    math.big.addMulVVWW.spec (GF := GF) (hG := hG) := fun z x y zs xs ys dx dy m a hx hy ax ay => by
  wp_start as H
  wp_auto
  wp_apply wp_addMulVVWW_g z x y zs xs ys dx dy m a hx hy ax ay $$ [$H] as %c Hr
  iapply HΦ $$ Hr

end proof

end Perennial
