/- The proof of `math/big.nat.probablyPrimeMillerRabin`. -/
module

public import Perennial.Spec.math.big.nat__probablyPrimeMillerRabin
public import Perennial.Proof.math.big.BinaryProducts
public import Perennial.Spec.math.big.nat__expNN
public import Perennial.Spec.math.big.nat__sqr
public import Perennial.Spec.math.big.nat__div
public import Perennial.Spec.math.big.nat__cmp
public import Perennial.Spec.math.big.nat__add
public import Perennial.Spec.math.big.nat__sub
public import Perennial.Spec.math.big.nat__rsh
public import Perennial.Spec.math.big.nat__trailingZeroBits
public import Perennial.Spec.math.big.nat__bitLen
public import Perennial.Spec.math.big.nat__set
public import Perennial.Spec.math.big.nat__random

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

theorem math.big.nat.probablyPrimeMillerRabin.wp_proof
    (wp_expNN : math.big.nat.expNN.spec (GF := GF) (hG := hG))
    (wp_sqr : math.big.nat.sqr.spec (GF := GF) (hG := hG))
    (wp_div : math.big.nat.div.spec (GF := GF) (hG := hG))
    (wp_cmp : math.big.nat.cmp.spec (GF := GF) (hG := hG))
    (wp_add : math.big.nat.add.spec (GF := GF) (hG := hG))
    (wp_sub : math.big.nat.sub.spec (GF := GF) (hG := hG))
    (wp_rsh : math.big.nat.rsh.spec (GF := GF) (hG := hG))
    (wp_trailingZeroBits : math.big.nat.trailingZeroBits.spec (GF := GF) (hG := hG))
    (wp_bitLen : math.big.nat.bitLen.spec (GF := GF) (hG := hG))
    (wp_set : math.big.nat.set.spec (GF := GF) (hG := hG))
    (wp_NewSource : math.rand.NewSource.spec (GF := GF) (hG := hG))
    (wp_New : math.rand.New.spec (GF := GF) (hG := hG))
    (wp_random : math.big.nat.random.spec (GF := GF) (hG := hG)) :
    math.big.nat.probablyPrimeMillerRabin.spec (GF := GF) (hG := hG) :=
  math.big.wp_millerRabinFor (P := fun _ => True)
    (by simp) wp_expNN (math.big.binarySqr.of_sqr wp_sqr) (math.big.magnitudeDiv.unrestricted wp_div)
    wp_cmp wp_add wp_sub wp_rsh wp_trailingZeroBits wp_bitLen wp_set wp_NewSource wp_New wp_random

end proof

end Perennial
