/- The proof of `math/big.nat.divLarge`. -/
module

public import Perennial.Spec.math.big.nat__divLarge
public import Perennial.Spec.math.big.nat__divRecursive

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

theorem math.big.nat.divLarge.wp_proof
    (wp_divRecursive : math.big.nat.divRecursive.spec (GF := GF) (hG := hG))
    (wp_save : math.big.stack.save.spec (GF := GF) (hG := hG))
    (wp_nat : math.big.stack.nat.spec (GF := GF) (hG := hG))
    (wp_restore : math.big.stack.restore.spec (GF := GF) (hG := hG))
    (wp_nlz : math.big.nlz.spec (GF := GF) (hG := hG))
    (wp_make : math.big.nat.make.spec (GF := GF) (hG := hG))
    (wp_lshVU : math.big.lshVU.spec (GF := GF) (hG := hG))
    (wp_alias : math.big.alias.spec (GF := GF) (hG := hG))
    (wp_divBasic : math.big.nat.divBasic.spec (GF := GF) (hG := hG))
    (wp_rshVU : math.big.rshVU.spec (GF := GF) (hG := hG))
    (wp_norm : math.big.nat.norm.spec (GF := GF) (hG := hG)) :
    math.big.nat.divLarge.spec (GF := GF) (hG := hG) :=
  math.big.wp_divLarge wp_save wp_nat wp_restore wp_nlz wp_make wp_lshVU wp_alias
    wp_divBasic wp_rshVU wp_norm wp_divRecursive

end proof

end Perennial
