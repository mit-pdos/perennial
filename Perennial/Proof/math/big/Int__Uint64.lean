/-
The proof of `math/big.(*Int).Uint64`.
-/
module

public import Perennial.Spec.math.big.Int__Uint64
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

theorem math.big.Int.Uint64.wp_frac (dq : DFrac)
    (wp_low64 : math.big.low64.spec (GF := GF) (hG := hG)) :
    math.big.Int.Uint64.fracSpec (GF := GF) (hG := hG) dq := fun p z hr => by
  wp_start as H
  unfold ownInt
  icases H with ⟨%x, %ws, Hp, Hws, Hcap, %Hz, %Hnorm⟩
  icases readIntHeader _ _ _ $$ Hp with ⟨Hpn, Hpa, Hpc⟩
  wp_auto
  wp_apply wp_low64 $$ [Hws] with Hws
  · iexact Hws
  have h : z = natValue ws := by
    have := natValue_nonneg ws
    split at Hz <;> omega
  have hw := natValue_small ws (by omega)
  rw [show ws.headD (W64 0) = W64 z by rw [h, hw]; word]
  ihave Hp := Hpc $$ Hpn Hpa
  iapply HΦ
  iexists x, ws
  iframe
  ipureintro
  exact ⟨Hz, Hnorm⟩

theorem math.big.Int.Uint64.wp_proof
    (wp_low64 : math.big.low64.spec (GF := GF) (hG := hG)) :
    math.big.Int.Uint64.spec (GF := GF) (hG := hG) :=
  math.big.Int.Uint64.wp_frac (.own 1) wp_low64

end proof

end Perennial
