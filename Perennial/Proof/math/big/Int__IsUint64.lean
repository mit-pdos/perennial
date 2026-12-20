/-
The proof of `math/big.(*Int).IsUint64`.
-/
module

public import Perennial.Spec.math.big.Int__IsUint64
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

theorem math.big.Int.IsUint64.wp_frac (dq : DFrac) :
    math.big.Int.IsUint64.fracSpec (GF := GF) (hG := hG) dq := fun p z => by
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
  cases Hneg : x.neg'
  case' false =>
    have he : (0 ≤ z ∧ z < 2 ^ 64) ↔ sint.Z x.abs'.len ≤ sint.Z (W64 1) := by
      simp [Hneg] at Hz
      have : sint.Z (W64 1) = 1 := rfl
      omega
    rw [show decide (0 ≤ z ∧ z < 2 ^ 64) = decide (sint.Z x.abs'.len ≤ sint.Z (W64 1)) from
      decide_eq_decide.mpr he]
  case' true =>
    have hpos := natValue_pos ws (fun h => by have := Hnorm.2 h; simp [Hneg] at this) Hnorm.1
    have hz : z < 0 := by simp [Hz, Hneg, hpos]
    rw [decide_eq_false (show ¬(0 ≤ z ∧ z < 2 ^ 64) by omega)]
  all_goals
    wp_auto
    ihave Hp := Hpc $$ Hpn Hpa
    iapply HΦ
    iexists x, ws
    iframe
    ipureintro
    exact ⟨Hz, Hnorm⟩

theorem math.big.Int.IsUint64.wp_proof :
    math.big.Int.IsUint64.spec (GF := GF) (hG := hG) :=
  math.big.Int.IsUint64.wp_frac (.own 1)

end proof

end Perennial
