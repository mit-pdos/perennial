/-
The proof of `math/big.subVV`.
-/
module

public import Perennial.Spec.math.big.subVV
public import Perennial.Spec.math.big.subVV_g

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

theorem math.big.subVV.wp_proof
    (wp_subVV_g : math.big.subVV_g.spec (GF := GF) (hG := hG)) :
    math.big.subVV.spec (GF := GF) (hG := hG) := fun z x y zs xs ys dx dy hx hy ax ay => by
  wp_start as H
  wp_auto
  wp_apply wp_subVV_g z x y zs xs ys dx dy hx hy ax ay $$ [$H] as %c Hr
  iapply HΦ $$ Hr

end proof

end Perennial
