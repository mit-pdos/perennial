/-
The proof of `math/big.Int.TrailingZeroBits`.
-/
module

public import Perennial.Spec.math.big.Int__TrailingZeroBits
public import Perennial.Spec.math.big.nat__trailingZeroBits
public import Perennial.Proof.math.big.Fractional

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

theorem math.big.Int.TrailingZeroBits.wp_frac (dq : DFrac)
    (wp_trailingZeroBits : math.big.nat.trailingZeroBits.spec (GF := GF) (hG := hG)) :
    math.big.Int.TrailingZeroBits.fracSpec (GF := GF) (hG := hG) dq := fun p z => by
  wp_start as H
  unfold ownInt
  icases H with ⟨%a, %ws, Hp, Hws, Hc, %hz, %hn⟩
  icases readIntHeader _ _ _ $$ Hp with ⟨Hpn, Hpa, Hpc⟩
  wp_auto
  wp_method_call
  wp_auto
  wp_apply wp_trailingZeroBits _ ws _ hn.1 $$ [$Hws] as %r ⟨Hws, %hr⟩
  ihave Hp := Hpc $$ Hpn Hpa
  iapply HΦ
  isplitl [Hp Hws Hc]
  · iexists a, ws
    iframe
    ipureintro
    exact ⟨hz, hn⟩
  ipureintro
  rw [hr, hz]
  split <;> simp

theorem math.big.Int.TrailingZeroBits.wp_proof
    (wp_trailingZeroBits : math.big.nat.trailingZeroBits.spec (GF := GF) (hG := hG)) :
    math.big.Int.TrailingZeroBits.spec (GF := GF) (hG := hG) :=
  math.big.Int.TrailingZeroBits.wp_frac (.own 1) wp_trailingZeroBits

end proof

end Perennial
