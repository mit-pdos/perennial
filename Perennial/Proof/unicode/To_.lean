/-
The proof of `unicode.To`.
-/
module

public import Perennial.Spec.unicode.To_
public import Perennial.Spec.unicode.to

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : unicode.Assumptions]

theorem unicode.To.wp_proof (wp_to : unicode.to.spec (GF := GF) (hG := hG)) :
    unicode.To.spec (GF := GF) (hG := hG) := by
  intro c r
  wp_start as %Hc
  ihave #Hpkg : isPkgInit (PROP := IProp GF) pkg_id.unicode $$ []
  · iPkgInit
  ihave #Hinit := unicode.isInit_access $$ Hpkg
  icases Hinit with ⟨-, -, ⟨%slR, #HR, #HslR⟩, -⟩
  wp_auto
  wp_apply wp_to c r slR
  · iframe HslR; ipureintro; exact Hc
  iapply HΦ; itrivial

end proof

end Perennial
