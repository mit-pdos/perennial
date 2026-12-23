/-
The proof of `strconv.AppendBool`.
-/
module

public import Perennial.Spec.strconv.AppendBool
public import Perennial.Spec.internal.strconv.AppendBool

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

theorem strconv.AppendBool.wp_proof
    (wp_AppendBool : internal.strconv.AppendBool.spec (GF := GF) (hG := hG)) :
    strconv.AppendBool.spec (GF := GF) (hG := hG) := by
  intro dst bs b
  wp_start as ⟨Hd, Hcap⟩
  wp_auto
  wp_apply wp_AppendBool _ _ _ $$ [$Hd $Hcap] as %d' Hd'
  iapply HΦ $$ Hd'

end proof

end Perennial
