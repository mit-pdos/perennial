/- The proof of `math/big.nat.div`. -/
module

public import Perennial.Spec.math.big.nat__div
public import Perennial.Spec.math.big.nat__divLarge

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

theorem math.big.nat.div.wp_proof
    (wp_divLarge : math.big.nat.divLarge.spec (GF := GF) (hG := hG))
    (wp_divW : math.big.nat.divW.spec (GF := GF) (hG := hG))
    (wp_setWord : math.big.nat.setWord.spec (GF := GF) (hG := hG))
    (wp_set : math.big.nat.set.spec (GF := GF) (hG := hG))
    (wp_cmp : math.big.nat.cmp.spec (GF := GF) (hG := hG))
    (wp_getStack : math.big.getStack.spec (GF := GF) (hG := hG))
    (wp_free : math.big.stack.free.spec (GF := GF) (hG := hG)) :
    math.big.nat.div.spec (GF := GF) (hG := hG) :=
  math.big.wp_magnitudeDiv wp_divLarge wp_divW wp_setWord wp_set wp_cmp wp_getStack wp_free

end proof

end Perennial
