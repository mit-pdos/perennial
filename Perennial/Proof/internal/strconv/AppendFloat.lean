/-
The proof of `internal.strconv.AppendFloat`.
-/
module

public import Perennial.Spec.internal.strconv.AppendFloat
public import Perennial.Spec.internal.strconv.genericFtoa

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

theorem internal.strconv.AppendFloat.wp_proof
    (wp_genericFtoa : internal.strconv.genericFtoa.spec (GF := GF) (hG := hG)) :
    internal.strconv.AppendFloat.spec (GF := GF) (hG := hG) := by
  intro dst bs x
  wp_start as H
  wp_auto
  wp_apply wp_genericFtoa $$ [$H] as %d' H
  iapply HΦ
  iexact H

end proof

end Perennial
