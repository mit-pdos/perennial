/- The proof of `math/big.Int.modSqrt3Mod4Prime`. -/
module

public import Perennial.Spec.math.big.Int__modSqrt3Mod4Prime
public import Perennial.Spec.math.big.Int__Exp
public import Perennial.Spec.math.big.nat__cmp
public import Perennial.Spec.math.big.nat__add
public import Perennial.Spec.math.big.nat__sub
public import Perennial.Spec.math.big.Int__Rsh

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

theorem math.big.Int.modSqrt3Mod4Prime.wp_proof
    (wp_Exp : math.big.Int.Exp.spec (GF := GF) (hG := hG))
    (wp_cmp : math.big.nat.cmp.spec (GF := GF) (hG := hG))
    (wp_add : math.big.nat.add.spec (GF := GF) (hG := hG))
    (wp_sub : math.big.nat.sub.spec (GF := GF) (hG := hG))
    (wp_Rsh : math.big.Int.Rsh.spec (GF := GF) (hG := hG)) :
    math.big.Int.modSqrt3Mod4Prime.spec (GF := GF) (hG := hG) :=
  math.big.wp_root3 (P := fun _ => True)
    (by simp) (math.big.rootPower.of_exp wp_Exp)
    wp_cmp wp_add wp_sub wp_Rsh

end proof

end Perennial
