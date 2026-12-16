/-
The proof of `math/big.(*Int).IsInt64`.
-/
module

public import Perennial.Spec.math.big.Int__IsInt64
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

theorem math.big.Int.IsInt64.wp_frac (dq : DFrac)
    (wp_low64 : math.big.low64.spec (GF := GF) (hG := hG)) :
    math.big.Int.IsInt64.fracSpec (GF := GF) (hG := hG) dq := fun p z => by
  wp_start as H
  unfold ownInt
  icases H with ⟨%x, %ws, Hp, Hws, Hcap, %Hz, %Hnorm⟩
  icases readIntHeader _ _ _ $$ Hp with ⟨Hpn, Hpa, Hpc⟩
  ihave %Hlen := ownSlice_len _ _ _ $$ Hws
  have hlen : (ws.length : _root_.Int) = sint.Z x.abs'.len := by
    rw [Hlen.1]
    word
  have hsmall := natValue_lt_word ws Hnorm.1
  have hnn := natValue_nonneg ws
  wp_auto
  have hone : sint.Z (W64 1) = 1 := rfl
  wp_if_destruct
  · wp_apply wp_low64 $$ [Hws] with Hws
    · iexact Hws
    have hw := natValue_small ws (by omega)
    generalize ws.headD (W64 0) = w at hw ⊢
    have hs : sint.Z (W64 0) ≤ sint.Z w ↔ natValue ws < 2 ^ 63 := by rw [hw]; word
    have hm : w = -w ↔ natValue ws = 0 ∨ natValue ws = 2 ^ 63 := by rw [hw]; word
    wp_if_destruct
    · rw [decide_eq_true (show -2 ^ 63 ≤ z ∧ z < 2 ^ 63 by split at Hz <;> omega)]
      ihave Hp := Hpc $$ Hpn Hpa
      iapply HΦ
      iexists x, ws
      iframe
      ipureintro
      exact ⟨Hz, Hnorm⟩
    cases Hneg : x.neg'
    case' false =>
      rw [decide_eq_false (show ¬(-2 ^ 63 ≤ z ∧ z < 2 ^ 63) by simp [Hneg] at Hz; omega)]
      wp_auto
    case' true =>
      have he : (-2 ^ 63 ≤ z ∧ z < 2 ^ 63) ↔ w = -w := by rw [hm]; simp [Hneg] at Hz; omega
      wp_auto
      rw [decide_eq_decide.mpr he]
    all_goals
      ihave Hp := Hpc $$ Hpn Hpa
      iapply HΦ
      iexists x, ws
      iframe
      ipureintro
      exact ⟨Hz, Hnorm⟩
  · rw [decide_eq_false (show ¬(-2 ^ 63 ≤ z ∧ z < 2 ^ 63) by split at Hz <;> omega)]
    ihave Hp := Hpc $$ Hpn Hpa
    iapply HΦ
    iexists x, ws
    iframe
    ipureintro
    exact ⟨Hz, Hnorm⟩

theorem math.big.Int.IsInt64.wp_proof
    (wp_low64 : math.big.low64.spec (GF := GF) (hG := hG)) :
    math.big.Int.IsInt64.spec (GF := GF) (hG := hG) :=
  math.big.Int.IsInt64.wp_frac (.own 1) wp_low64

end proof

end Perennial
