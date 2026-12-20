/-
The proof of `math.bits.Sub`.
-/
module

public import Perennial.Spec.math.bits.Sub
public import Perennial.Spec.math.bits.Sub64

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

theorem math.bits.Sub.wp_proof
    (wp_Sub64 : math.bits.Sub64.spec (GF := GF) (hG := hG)) :
    math.bits.Sub.spec (GF := GF) (hG := hG) := fun x y c hc => by
  wp_start
  wp_auto
  wp_apply wp_Sub64 x y c hc as %r %f %h
  iapply HΦ
  ipureintro
  exact h

end proof

end Perennial
