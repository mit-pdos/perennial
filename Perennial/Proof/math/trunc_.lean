/-
The proof of `math.trunc`.
-/
module

public import Perennial.Spec.math.trunc_
public import Perennial.Golang.Theory.FloatInt
public import Perennial.Spec.math.Abs
public import Perennial.Spec.math.Copysign
public import Perennial.Spec.math.Float64bits
public import Perennial.Spec.math.Float64frombits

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

theorem math.trunc.wp_proof
    (wp_Abs : math.Abs.spec (GF := GF) (hG := hG))
    (wp_Copysign : math.Copysign.spec (GF := GF) (hG := hG))
    (wp_Float64bits : math.Float64bits.spec (GF := GF) (hG := hG))
    (wp_Float64frombits : math.Float64frombits.spec (GF := GF) (hG := hG)) :
    math.trunc.spec (GF := GF) (hG := hG) := by
  intro x
  wp_start
  (try wp_auto)
  wp_apply wp_Abs
  (try wp_auto)
  rw [float64_abs_lt_one]
  wp_if_destruct
  · wp_apply wp_Copysign
    (try wp_auto)
    wp_end
    ipureintro
    exact decode_trunc_small x Hif
  rename_i Hlt
  (try wp_auto)
  repeat' (first
    | wp_end
    | (wp_apply wp_Float64bits; (try wp_auto))
    | (wp_apply wp_Float64frombits; (try wp_auto))
    | wp_auto
    | wp_if_destruct)
  · ipureintro
    have := (e_val x).mp Hif
    exact decode_clear_low x this.1 this.2
  · ipureintro
    have : 1075 ≤ x.toNat / 2 ^ 52 % 2 ^ 11 := by
      rcases Nat.lt_or_ge (x.toNat / 2 ^ 52 % 2 ^ 11) 1075 with h | h
      · exact absurd ((e_val x).mpr ⟨by omega, h⟩) Hif
      · exact h
    exact decode_trunc_large x this

end proof

end Perennial
