/-
The proof of `math/big.nlz`.
-/
module

public import Perennial.Spec.math.big.nlz
public import Perennial.Spec.math.bits.LeadingZeros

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

theorem math.big.nlz.wp_proof
    (wp_LeadingZeros : math.bits.LeadingZeros.spec (GF := GF) (hG := hG)) :
    math.big.nlz.spec (GF := GF) (hG := hG) := fun x => by
  wp_start
  wp_auto
  wp_apply wp_LeadingZeros x as %s %hs
  iapply HΦ
  ipureintro; exact hs

end proof

end Perennial
