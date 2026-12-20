/-
The proof of `math/big.mulAddVWW`.
-/
module

public import Perennial.Spec.math.big.mulAddVWW
public import Perennial.Spec.math.big.mulAddVWW_g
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

theorem math.big.mulAddVWW.wp_proof
    (wp_mulAddVWW_g : math.big.mulAddVWW_g.spec (GF := GF) (hG := hG)) :
    math.big.mulAddVWW.spec (GF := GF) (hG := hG) := fun z x zs xs dx m a hx ax => by
  wp_start as H
  wp_auto
  wp_apply wp_mulAddVWW_g z x zs xs dx m a hx ax $$ [$H] as %c Hr
  iapply HΦ $$ Hr

end proof

end Perennial
