/-
The proof of `math.bits.Sub64`.
-/
module

public import Perennial.Spec.math.bits.Sub64
public import Perennial.Proof.math.bits.Carry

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

theorem math.bits.Sub64.wp_proof :
    math.bits.Sub64.spec (GF := GF) (hG := hG) := fun x y c hc => by
  wp_start
  wp_auto
  iapply HΦ
  ipureintro
  exact borrow_exact x y c hc

end proof

end Perennial
