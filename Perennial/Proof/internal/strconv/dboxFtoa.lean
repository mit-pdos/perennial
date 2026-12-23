/-
The proof of `internal.strconv.dboxFtoa`.
-/
module

public import Perennial.Spec.internal.strconv.dboxFtoa
public import Perennial.Spec.internal.strconv.dboxFtoa64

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

theorem internal.strconv.dboxFtoa.wp_proof
    (wp_dboxFtoa64 : internal.strconv.dboxFtoa64.spec (GF := GF) (hG := hG)) :
    internal.strconv.dboxFtoa.spec (GF := GF) (hG := hG) := by
  intro d dv xs m n dn hx hn
  wp_start as ⟨Hd, Hs⟩
  wp_auto
  wp_apply wp_dboxFtoa64 _ _ _ _ _ _ hx hn $$ [$Hd $Hs] as H
  iapply HΦ
  iexact H

end proof

end Perennial
