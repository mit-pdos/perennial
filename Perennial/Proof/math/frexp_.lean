/-
The proof of `math.frexp`.
-/
module

public import Perennial.Spec.math.frexp_
public import Perennial.Spec.math.IsInf
public import Perennial.Spec.math.IsNaN
public import Perennial.Spec.math.normalize
public import Perennial.Spec.math.Float64bits
public import Perennial.Spec.math.Float64frombits

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : math.Assumptions]

theorem math.frexp.wp_proof
    (wp_IsInf : math.IsInf.spec (GF := GF) (hG := hG))
    (wp_IsNaN : math.IsNaN.spec (GF := GF) (hG := hG))
    (wp_normalize : math.normalize.spec (GF := GF) (hG := hG))
    (wp_Float64bits : math.Float64bits.spec (GF := GF) (hG := hG))
    (wp_Float64frombits : math.Float64frombits.spec (GF := GF) (hG := hG)) :
    math.frexp.spec (GF := GF) (hG := hG) := by
  intro f
  wp_start
  by_cases normal : math.normal64 f
  · obtain ⟨zero, inf, ninf, nan, norm⟩ := normal
    wp_auto
    rw [zero]; wp_auto
    wp_apply wp_IsInf as %b %hb
    rw [show b = false by simp [inf, ninf] at hb; exact hb]
    wp_auto
    wp_apply wp_IsNaN
    rw [nan]; wp_auto
    wp_apply wp_normalize as %y %e %hy
    obtain ⟨rfl, rfl⟩ := hy norm
    wp_apply wp_Float64bits
    wp_apply wp_Float64frombits
    iapply HΦ; ipureintro; intro _; refine ⟨rfl, ?_⟩; simp
  (try wp_auto)
  repeat' (first
    | (iapply HΦ; ipureintro; exact fun h => absurd h normal)
    | (wp_apply wp_IsInf as %_ -; (try wp_auto))
    | (wp_apply wp_IsNaN; (try wp_auto))
    | (wp_apply wp_normalize as %_ %_ -; (try wp_auto))
    | (wp_apply wp_Float64bits; (try wp_auto))
    | (wp_apply wp_Float64frombits; (try wp_auto))
    | wp_auto
    | wp_if_destruct)

end proof

end Perennial
