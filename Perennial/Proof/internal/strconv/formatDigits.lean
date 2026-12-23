/-
The proof of `internal.strconv.formatDigits`.
-/
module

public import Perennial.Spec.internal.strconv.formatDigits
public import Perennial.Spec.internal.strconv.fmtF

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : internal.strconv.Assumptions]

theorem internal.strconv.formatDigits.wp_proof
    (wp_fmtF : internal.strconv.fmtF.spec (GF := GF) (hG := hG)) :
    internal.strconv.formatDigits.spec (GF := GF) (hG := hG) := by
  intro dst bs sh neg dv prec
  wp_start as H
  wp_auto
  wp_apply wp_fmtF $$ [$H] as %d' H
  iapply HΦ
  iexact H

end proof

end Perennial
