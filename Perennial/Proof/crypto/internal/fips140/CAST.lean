/-
The proof of `crypto.internal.fips140.CAST`, over its Go model.
-/
module

public import Perennial.Spec.crypto.internal.fips140.CAST
public import Perennial.Spec.strings.ContainsAny

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : crypto.internal.fips140.Assumptions]

theorem crypto.internal.fips140.CAST.wp_proof
    (wp_ContainsAny : strings.ContainsAny.spec (GF := GF) (hG := hG)) :
    crypto.internal.fips140.CAST.spec (GF := GF) (hG := hG) := by
  intro name f Hname
  wp_start
  ihave #HEnabled := crypto.internal.fips140.isInit_access $$ Hpkg
  wp_auto
  wp_apply wp_ContainsAny as %b %Hb
  have Hb' : b = false := by
    cases b
    · rfl
    · obtain ⟨c, hc, hin⟩ := Hb (by decide) rfl
      exact absurd hin (Hname c hc)
  subst Hb'
  wp_auto
  iapply HΦ
  itrivial

end proof

end Perennial
