/-
The proof of `math.bits.LeadingZeros`.
-/
module

public import Perennial.Spec.math.bits.LeadingZeros
public import Perennial.Spec.math.bits.Len
public import Perennial.Proof.math.bits.Leading

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : math.bits.Assumptions]

theorem math.bits.LeadingZeros.wp_proof
    (wp_Len : math.bits.Len.spec (GF := GF) (hG := hG)) :
    math.bits.LeadingZeros.spec (GF := GF) (hG := hG) := fun x => by
  wp_start
  wp_auto
  wp_apply wp_Len x as %l %hl
  iapply HΦ
  ipureintro
  exact math.bits.leading_bound x l hl

end proof

end Perennial
