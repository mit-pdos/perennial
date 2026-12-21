/-
The proof of `math.log2`.
-/
module

public import Perennial.Spec.math.log2_
public import Perennial.Spec.math.Frexp
public import Perennial.Spec.math.Log
public import Perennial.Golang.Theory.Float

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

theorem math.log2.wp_proof
    (frexp : math.Frexp.spec (GF := GF) (hG := hG))
    (log : math.Log.spec (GF := GF) (hG := hG)) :
    math.log2.spec (GF := GF) (hG := hG) := fun x => by
  wp_start
  wp_auto
  wp_apply frexp as %fr %e %h
  generalize eq : float64Eq fr (W64 4602678819172646912) = b
  cases b
  · wp_auto
    wp_apply log as %l %hl
    wp_apply wp_float64_mul as %prod %mul
    wp_apply wp_float64_add as %y %add
    iapply HΦ; ipureintro; intro norm
    have hf : fr = math.logFraction x := (h norm).1
    have he : e = math.logExponent x := (h norm).2
    subst fr e
    rw [eq, ite_eq_right (by decide)]
    intro dom
    rw [hl dom] at mul
    exact ⟨prod, mul, add⟩
  wp_auto
  iapply HΦ; ipureintro; intro norm
  have hf : fr = math.logFraction x := (h norm).1
  have he : e = math.logExponent x := (h norm).2
  subst fr e
  rw [ite_eq_left eq]

end proof

end Perennial
