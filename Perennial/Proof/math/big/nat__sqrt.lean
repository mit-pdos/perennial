/- The proof of `math/big.nat.sqrt`. -/
module

public import Perennial.Spec.math.big.nat__sqrt
public import Perennial.Spec.math.big.nat__div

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

theorem math.big.nat.sqrt.wp_proof
    (wp_div : math.big.nat.div.spec (GF := GF) (hG := hG))
    (wp_cmp : math.big.nat.cmp.spec (GF := GF) (hG := hG))
    (wp_set : math.big.nat.set.spec (GF := GF) (hG := hG))
    (wp_alias : math.big.alias.spec (GF := GF) (hG := hG))
    (wp_getStack : math.big.getStack.spec (GF := GF) (hG := hG))
    (wp_free : math.big.stack.free.spec (GF := GF) (hG := hG))
    (wp_setUint64 : math.big.nat.setUint64.spec (GF := GF) (hG := hG))
    (wp_bitLen : math.big.nat.bitLen.spec (GF := GF) (hG := hG))
    (wp_lsh : math.big.nat.lsh.spec (GF := GF) (hG := hG))
    (wp_rsh : math.big.nat.rsh.spec (GF := GF) (hG := hG))
    (wp_add : math.big.nat.add.spec (GF := GF) (hG := hG)) :
    math.big.nat.sqrt.spec (GF := GF) (hG := hG) :=
  math.big.wp_magnitudeRoot wp_div wp_cmp wp_set wp_alias wp_getStack wp_free
    wp_setUint64 wp_bitLen wp_lsh wp_rsh wp_add

end proof

end Perennial
