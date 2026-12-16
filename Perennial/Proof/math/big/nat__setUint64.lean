/-
The proof of `math/big.nat.setUint64`.
-/
module

public import Perennial.Spec.math.big.nat__setUint64
public import Perennial.Spec.math.big.nat__setWord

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

theorem math.big.nat.setUint64.wp_proof
    (wp_setWord : math.big.nat.setWord.spec (GF := GF) (hG := hG)) :
    math.big.nat.setUint64.spec (GF := GF) (hG := hG) := fun s ws x => by
  wp_start as H
  wp_auto
  wp_method_call
  wp_auto
  wp_apply wp_setWord $$ H as %r Hr
  iapply HΦ $$ Hr

end proof

end Perennial
