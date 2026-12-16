/-
The proof of `math.log`.
-/
module

public import Perennial.Spec.math.log_
public import Perennial.Spec.math.IsNaN
public import Perennial.Spec.math.IsInf
public import Perennial.Spec.math.NaN
public import Perennial.Spec.math.Inf
public import Perennial.Spec.math.Frexp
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

set_option maxHeartbeats 1500000 in
theorem math.log.wp_proof
    (wp_IsNaN : math.IsNaN.spec (GF := GF) (hG := hG))
    (wp_IsInf : math.IsInf.spec (GF := GF) (hG := hG))
    (wp_NaN : math.NaN.spec (GF := GF) (hG := hG))
    (wp_Inf : math.Inf.spec (GF := GF) (hG := hG))
    (wp_Frexp : math.Frexp.spec (GF := GF) (hG := hG)) :
    math.log.spec (GF := GF) (hG := hG) := by
  intro x
  wp_start
  wp_auto
  repeat' (first
    | wp_end
    | (wp_apply wp_IsNaN; (try wp_auto))
    | (wp_apply wp_IsInf as %_ -; (try wp_auto))
    | (wp_apply wp_NaN; (try wp_auto))
    | (wp_apply wp_Inf as %_ -; (try wp_auto))
    | (wp_apply wp_Frexp as %_ %_ -; (try wp_auto))
    | (wp_apply wp_float64_mul as %_ -; (try wp_auto))
    | (wp_apply wp_float64_add as %_ -; (try wp_auto))
    | (wp_apply wp_float64_sub as %_ -; (try wp_auto))
    | (wp_apply wp_float64_div as %_ -; (try wp_auto))
    | wp_if_destruct
    | (wp_if_bool; wp_if_destruct))

end proof

end Perennial
