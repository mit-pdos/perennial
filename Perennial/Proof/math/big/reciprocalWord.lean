/-
The proof of `math/big.reciprocalWord`.
-/
module

public import Perennial.Spec.math.big.reciprocalWord
public import Perennial.Spec.math.big.nlz
public import Perennial.Spec.math.bits.Div
public import Perennial.Proof.math.bits.Division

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

theorem math.big.reciprocalWord.wp_proof
    (wp_Div : math.bits.Div.spec (GF := GF) (hG := hG))
    (wp_nlz : math.big.nlz.spec (GF := GF) (hG := hG)) :
    math.big.reciprocalWord.spec (GF := GF) (hG := hG) := fun x hx => by
  wp_start
  wp_auto
  wp_apply wp_nlz x as %s %hs
  rcases hs with ⟨hz, -⟩ | hs
  · exfalso; word
  let d := x <<< s
  have he : uint.Z d = uint.Z x * 2 ^ uint.nat s := math.bits.shift_scale x s hs.2.2
  have hd : 2^63 ≤ uint.Z d := by rw [he]; exact hs.2.1
  wp_apply wp_Div (~~~d) (W64 18446744073709551615) d (by word) as %q %r %hr
  iapply HΦ
  ipureintro
  refine ⟨s, hs, ?_⟩
  change (uint.Z q + 2^64) * uint.Z d < 2^128 ∧ 2^128 ≤ (uint.Z q + 2^64 + 1) * uint.Z d
  have hn : uint.Z (~~~d) = 2^64 - 1 - uint.Z d := by word
  rw [hn, show uint.Z (W64 18446744073709551615) = 2^64-1 by decide] at hr
  have : 0 ≤ uint.Z r := by word
  rw [Int.add_mul, Int.add_mul, Int.add_mul, Int.one_mul]
  omega

end proof

end Perennial
