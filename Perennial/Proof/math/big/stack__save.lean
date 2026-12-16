/-
The proof of `math/big.stack.save`.
-/
module

public import Perennial.Spec.math.big.stack__save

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

theorem math.big.stack.save.wp_proof :
    math.big.stack.save.spec (GF := GF) (hG := hG) := fun p s => by
  wp_start as Hp
  wp_auto
  iapply HΦ
  iframe

end proof

end Perennial
