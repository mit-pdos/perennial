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
public import Perennial.Proof.math.LogBounds

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
open math.LogEval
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
  by_cases domain : math.logDomain x
  · obtain ⟨hx, boundary⟩ := domain
    obtain ⟨lo, hi, _⟩ := guards hx
    wp_auto
    rw [lo]; wp_auto
    wp_apply wp_Inf as %inf %hinf
    rw [show inf = W64 0x7ff0000000000000 from hinf.trans (ite_eq_right (by decide))]
    rw [hi]; wp_auto
    wp_apply wp_Frexp as %fr %ki %h
    have hf : fr = math.logFraction x := (h (normal hx)).1
    rw [hf, boundary]; wp_auto
    wp_apply wp_log as %y %hy
    iapply HΦ; ipureintro; exact fun _ => hy hx
  wp_auto
  repeat' (first
    | (iapply HΦ; ipureintro; exact fun h => absurd h domain)
    | (wp_apply wp_Inf as %_ -; (try wp_auto))
    | (wp_apply wp_Frexp as %_ %_ -; (try wp_auto))
    | (wp_apply wp_log as %_ -; (try wp_auto))
    | (wp_apply wp_ChooseUint64 as %_ -; (try wp_auto))
    | (wp_apply wp_Float64frombits; (try wp_auto))
    | wp_if_destruct
    | (wp_if_bool; wp_if_destruct))

end proof

end Perennial
