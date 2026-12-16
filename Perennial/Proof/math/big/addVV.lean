/-
The proof of `math/big.addVV`.
-/
module

public import Perennial.Spec.math.big.addVV
public import Perennial.Spec.math.big.addVV_g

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

theorem math.big.addVV.wp_proof
    (wp_addVV_g : math.big.addVV_g.spec (GF := GF) (hG := hG)) :
    math.big.addVV.spec (GF := GF) (hG := hG) := fun z x y zs xs ys dx dy hx hy ax ay => by
  wp_start as H
  wp_auto
  wp_apply wp_addVV_g z x y zs xs ys dx dy hx hy ax ay $$ [$H] as %c Hr
  iapply HΦ $$ Hr

end proof

end Perennial
