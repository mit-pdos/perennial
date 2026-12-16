/- Specialize unbounded multiplication and squaring to binary exponentiation. -/
module

public import Perennial.Proof.math.big.BinaryStep
public import Perennial.Spec.math.big.nat__mul
public import Perennial.Spec.math.big.nat__sqr

@[expose] public section

noncomputable section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

theorem binaryMul.of_mul (mul : nat.mul.spec (GF := GF) (hG := hG)) :
    binaryMul (GF := GF) (hG := hG) (fun _ => True) :=
  fun p n z x y zs xs ys dx dy ax ay _ _ => mul p n z x y zs xs ys dx dy ax ay

theorem binarySqr.of_sqr (sqr : nat.sqr.spec (GF := GF) (hG := hG)) :
    binarySqr (GF := GF) (hG := hG) (fun _ => True) :=
  fun p n z x zs xs dx ax _ _ => sqr p n z x zs xs dx ax

end Perennial.math.big
