/-
The proof of `math.bits.Div`.
-/
module

public import Perennial.Spec.math.bits.Div
public import Perennial.Spec.math.bits.Div64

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

theorem math.bits.Div.wp_proof
    (wp_Div64 : math.bits.Div64.spec (GF := GF) (hG := hG)) :
    math.bits.Div.spec (GF := GF) (hG := hG) := fun hi lo y hy => by
  wp_start
  wp_auto
  wp_apply wp_Div64 hi lo y hy as %q %r %h
  iapply HΦ
  ipureintro; exact h

end proof

end Perennial
