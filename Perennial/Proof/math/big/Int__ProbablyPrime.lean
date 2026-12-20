/- The proof of `math/big.Int.ProbablyPrime`. -/
module

public import Perennial.Spec.math.big.Int__ProbablyPrime
public import Perennial.Spec.math.big.nat__probablyPrimeLucas
public import Perennial.Spec.math.big.nat__probablyPrimeMillerRabin
public import Perennial.Spec.math.big.nat__modW
public import Perennial.Spec.math.big.getStack
public import Perennial.Spec.math.big.stack__free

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

theorem math.big.Int.ProbablyPrime.wp_proof
    (wp_probablyPrimeLucas : math.big.nat.probablyPrimeLucas.spec (GF := GF) (hG := hG))
    (wp_probablyPrimeMillerRabin : math.big.nat.probablyPrimeMillerRabin.spec (GF := GF) (hG := hG))
    (wp_modW : math.big.nat.modW.spec (GF := GF) (hG := hG))
    (wp_getStack : math.big.getStack.spec (GF := GF) (hG := hG))
    (wp_free : math.big.stack.free.spec (GF := GF) (hG := hG)) :
    math.big.Int.ProbablyPrime.spec (GF := GF) (hG := hG) :=
  fun p x reps valid safe =>
    math.big.wp_probablyPrimeFor (P := fun _ => True) wp_probablyPrimeLucas
      wp_probablyPrimeMillerRabin wp_modW wp_getStack wp_free p x reps valid safe trivial

end proof

end Perennial
