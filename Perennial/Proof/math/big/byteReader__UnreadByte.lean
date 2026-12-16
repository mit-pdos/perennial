/-
The proof of `math/big.byteReader.UnreadByte`.
-/
module

public import Perennial.Spec.math.big.byteReader__UnreadByte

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

theorem math.big.byteReader.UnreadByte.wp_proof :
    math.big.byteReader.UnreadByte.spec (GF := GF) (hG := hG) := fun r P Q call => by
  wp_start as HP
  wp_auto
  wp_method_call
  wp_auto
  wp_apply call $$ [$HP] as %err HQ
  iapply HΦ; iframe

end proof

end Perennial
