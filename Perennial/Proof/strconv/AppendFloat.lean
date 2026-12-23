/-
The proof of `strconv.AppendFloat`.
-/
module

public import Perennial.Spec.strconv.AppendFloat
public import Perennial.Spec.internal.strconv.AppendFloat

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : strconv.Assumptions]

theorem strconv.AppendFloat.wp_proof
    (wp_AppendFloat : internal.strconv.AppendFloat.spec (GF := GF) (hG := hG)) :
    strconv.AppendFloat.spec (GF := GF) (hG := hG) := by
  intro dst bs x
  wp_start as H
  wp_auto
  wp_apply wp_AppendFloat $$ [$H] as %d' H
  unfold internal.strconv.appendedTo
  iapply HΦ
  iexact H

end proof

end Perennial
