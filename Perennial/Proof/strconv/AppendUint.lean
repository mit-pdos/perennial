/-
The proof of `strconv.AppendUint`.
-/
module

public import Perennial.Spec.strconv.AppendUint
public import Perennial.Spec.internal.strconv.AppendUint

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

theorem strconv.AppendUint.wp_proof
    (wp_AppendUint : internal.strconv.AppendUint.spec (GF := GF) (hG := hG)) :
    strconv.AppendUint.spec (GF := GF) (hG := hG) := by
  intro dst bs i base hb1 hb2
  wp_start as ⟨Hd, Hcap⟩
  wp_auto
  wp_apply wp_AppendUint dst bs i base hb1 hb2 $$ [$Hd $Hcap] as %d ⟨Hd, Hcap, Hundo⟩
  iapply HΦ
  iframe

end proof

end Perennial
