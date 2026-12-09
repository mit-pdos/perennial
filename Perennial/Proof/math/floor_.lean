/-
The proof of `math.floor`.
-/
module

public import Perennial.Spec.math.floor_
public import Perennial.Spec.math.IsNaN
public import Perennial.Spec.math.IsInf
public import Perennial.Spec.math.Modf
public import Perennial.Golang.Theory.Float
public import Perennial.Golang.Theory.FloatInt

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode ieee754

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : math.Assumptions]

theorem math.floor.wp_proof
    (wp_IsNaN : math.IsNaN.spec (GF := GF) (hG := hG))
    (wp_IsInf : math.IsInf.spec (GF := GF) (hG := hG))
    (wp_Modf : math.Modf.spec (GF := GF) (hG := hG)) :
    math.floor.spec (GF := GF) (hG := hG) := by
  intro x
  have h0 : sint.Z (W64 0) = 0 := by decide
  wp_start
  (try wp_auto)
  cases hx : binary64.decode x with
  | nan =>
    rw [float64Eq_of_nan _ hx]
    (try wp_auto)
    wp_apply wp_IsNaN
    (try wp_auto)
    rw [float64IsNaN_eq, hx, decide_eq_true (rfl : FloatValue.nan = FloatValue.nan)]
    (try wp_auto)
    wp_end
  | inf s =>
    rw [float64Eq_inf_zero hx]
    (try wp_auto)
    wp_apply wp_IsNaN
    (try wp_auto)
    rw [float64IsNaN_eq, hx, decide_eq_false (by simp)]
    (try wp_auto)
    wp_apply wp_IsInf as %b %Hb
    have hb : b = true := Hb.mpr (by rw [hx, h0]; cases s <;> simp)
    subst hb
    (try wp_auto)
    wp_end
  | finite s m =>
    have hrep := binary64.rep_of_decode hx
    have hm := hrep.nonneg
    rw [float64Eq_zero hx]
    wp_if_destruct
    · (try wp_auto)
      wp_end
      ipureintro
      rw [hx, FloatValue.floor_zero]
    have Hm0 : ¬ m = 0 := Hif
    (try wp_auto)
    wp_apply wp_IsNaN
    (try wp_auto)
    rw [float64IsNaN_eq, hx, decide_eq_false (by simp)]
    (try wp_auto)
    wp_apply wp_IsInf as %b %Hb
    have hb : b = false := by
      cases b
      · rfl
      · exfalso
        have := Hb.mp rfl
        rw [hx] at this
        simp at this
    subst hb
    (try wp_auto)
    rw [float64Lt_zero hx hm, decide_eq_false Hm0, Bool.not_false, Bool.and_true]
    cases s
    · (try wp_auto)
      wp_apply wp_Modf as %d %fr %Hm
      (try wp_auto)
      wp_end
      ipureintro
      rw [Hm.1, hx]
      rfl
    · (try wp_auto)
      wp_apply wp_float64_neg as %nx %Hnx
      (try wp_auto)
      wp_apply wp_Modf as %d %fr %Hm
      have hnx := binary64.decode_of_float64Neg Hnx
      rw [hx] at hnx
      obtain ⟨Hd, Hfr⟩ := Hm
      rw [hnx] at Hd Hfr
      simp only [FloatValue.trunc, FloatValue.fract, FloatValue.neg, Bool.not_true] at Hd Hfr
      (try wp_auto)
      rw [float64Eq_zero Hfr, ← decide_not]
      wp_if_destruct
      · have ⟨hceil, hrep1⟩ := hrep.ceil_of_fract_ne Hif
        wp_apply wp_float64_add as %d' %Hd'
        have hd' := decode_add_one Hd (by
          have h := Rat.le_floor_iff.mpr (show ((0 : Int) : Rat) ≤ m by rw [Rat.intCast_zero]; exact hm)
          exact_mod_cast h) hrep1 Hd'
        (try wp_auto)
        wp_apply wp_float64_neg as %y %Hy
        (try wp_auto)
        wp_end
        ipureintro
        rw [binary64.decode_of_float64Neg Hy, hd']
        simp only [FloatValue.neg, FloatValue.floor, Bool.not_false, ite_true, hceil]
        push_cast; rfl
      · (try wp_auto)
        wp_apply wp_float64_neg as %y %Hy
        (try wp_auto)
        wp_end
        ipureintro
        rw [binary64.decode_of_float64Neg Hy, Hd]
        simp only [FloatValue.neg, FloatValue.floor, Bool.not_false, ite_true,
          binary64.ceil_of_fract_eq (Classical.not_not.mp Hif)]

end proof

end Perennial
