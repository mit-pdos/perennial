/-
The proof of `math.archLog`.
-/
module

public import Perennial.Spec.math.archLog
public import Perennial.Spec.math.Inf
public import Perennial.Spec.math.Frexp
public import Perennial.Spec.math.log_
public import Perennial.Spec.internal.gomodel.ChooseUint64
public import Perennial.Spec.math.Float64frombits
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
theorem math.archLog.wp_proof
    (wp_Inf : math.Inf.spec (GF := GF) (hG := hG))
    (wp_Frexp : math.Frexp.spec (GF := GF) (hG := hG))
    (wp_log : math.log.spec (GF := GF) (hG := hG))
    (wp_ChooseUint64 : internal.gomodel.ChooseUint64.spec (GF := GF) (hG := hG))
    (wp_Float64frombits : math.Float64frombits.spec (GF := GF) (hG := hG)) :
    math.archLog.spec (GF := GF) (hG := hG) := by
  intro x
  wp_start
  wp_auto
  repeat' (first
    | wp_end
    | (wp_apply wp_Inf as %_ -; (try wp_auto))
    | (wp_apply wp_Frexp as %_ %_ -; (try wp_auto))
    | (wp_apply wp_log as %_ -; (try wp_auto))
    | (wp_apply wp_ChooseUint64 as %_ -; (try wp_auto))
    | (wp_apply wp_Float64frombits; (try wp_auto))
    | wp_if_destruct
    | (wp_if_bool; wp_if_destruct))

end proof

end Perennial
