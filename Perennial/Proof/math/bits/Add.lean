/-
The proof of `math.bits.Add`.
-/
module

public import Perennial.Spec.math.bits.Add
public import Perennial.Spec.math.bits.Add64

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

theorem math.bits.Add.wp_proof
    (wp_Add64 : math.bits.Add64.spec (GF := GF) (hG := hG)) :
    math.bits.Add.spec (GF := GF) (hG := hG) := fun x y c hc => by
  wp_start
  wp_auto
  wp_apply wp_Add64 x y c hc as %r %f %h
  iapply HΦ
  ipureintro
  exact h

end proof

end Perennial
