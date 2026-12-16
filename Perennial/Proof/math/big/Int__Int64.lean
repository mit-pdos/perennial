/-
The proof of `math/big.(*Int).Int64`.
-/
module

public import Perennial.Spec.math.big.Int__Int64
public import Perennial.Spec.math.big.low64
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

theorem math.big.Int.Int64.wp_frac (dq : DFrac)
    (wp_low64 : math.big.low64.spec (GF := GF) (hG := hG)) :
    math.big.Int.Int64.fracSpec (GF := GF) (hG := hG) dq := fun p z Hz => by
  wp_start as H
  unfold ownInt
  icases H with ⟨%x, %ws, Hp, Hws, Hcap, %Hz, %Hnorm⟩
  icases readIntHeader _ _ _ $$ Hp with ⟨Hpn, Hpa, Hpc⟩
  wp_auto
  wp_apply wp_low64 $$ [Hws] with Hws
  · iexact Hws
  have Hsmall := natValue_small ws (by split at Hz <;> omega)
  generalize ws.headD (W64 0) = w at Hsmall
  wp_auto
  cases Hneg : x.neg'
  all_goals
    simp only [Hneg, Bool.false_eq_true, ↓reduceIte] at Hz ⊢
    wp_auto
  · rw [show w = W64 z by rw [Hz, Hsmall]; word]
    ihave Hp := Hpc $$ Hpn Hpa
    iapply HΦ
    iexists x, ws
    iframe
    ipureintro
    exact ⟨by simp only [Hneg, Bool.false_eq_true, ↓reduceIte, Hz], Hnorm⟩
  · rw [show -w = W64 z by rw [Hz, Hsmall]; word]
    ihave Hp := Hpc $$ Hpn Hpa
    iapply HΦ
    iexists x, ws
    iframe
    ipureintro
    exact ⟨by simp only [Hneg, ↓reduceIte, Hz], Hnorm⟩

theorem math.big.Int.Int64.wp_proof
    (wp_low64 : math.big.low64.spec (GF := GF) (hG := hG)) :
    math.big.Int.Int64.spec (GF := GF) (hG := hG) :=
  math.big.Int.Int64.wp_frac (.own 1) wp_low64

end proof

end Perennial
