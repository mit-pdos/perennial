/- The proof of `math/big.Int.ModSqrt`. -/
module

public import Perennial.Spec.math.big.Int__ModSqrt
public import Perennial.Spec.math.big.Int__modSqrt3Mod4Prime
public import Perennial.Spec.math.big.Int__modSqrt5Mod8Prime
public import Perennial.Spec.math.big.Int__modSqrtTonelliShanks
public import Perennial.Spec.math.big.Int__Mod
public import Perennial.Spec.math.big.Jacobi
public import Perennial.Spec.math.big.Int__SetInt64
public import Perennial.Spec.math.big.Int__Cmp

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

theorem math.big.Int.ModSqrt.wp_proof
    (wp_modSqrt3Mod4Prime : math.big.Int.modSqrt3Mod4Prime.spec (GF := GF) (hG := hG))
    (wp_modSqrt5Mod8Prime : math.big.Int.modSqrt5Mod8Prime.spec (GF := GF) (hG := hG))
    (wp_modSqrtTonelliShanks : math.big.Int.modSqrtTonelliShanks.spec (GF := GF) (hG := hG))
    (wp_Mod : math.big.Int.Mod.spec (GF := GF) (hG := hG))
    (wp_Jacobi : math.big.Jacobi.spec (GF := GF) (hG := hG))
    (wp_SetInt64 : math.big.Int.SetInt64.spec (GF := GF) (hG := hG))
    (wp_Cmp : math.big.Int.Cmp.spec (GF := GF) (hG := hG)) :
    math.big.Int.ModSqrt.spec (GF := GF) (hG := hG) :=
  fun dst src prime z x p hp =>
    math.big.wp_modularRootFor (P := fun _ => True)
      (by simp) wp_modSqrt3Mod4Prime wp_modSqrt5Mod8Prime
      wp_modSqrtTonelliShanks (fun p q r x y h _ => wp_Mod p q r x y h)
      (fun p q x y h _ => wp_Jacobi p q x y h)
      wp_SetInt64 wp_Cmp dst src prime z x p hp trivial

end proof

end Perennial
