/-
The proof of `time.now`.
-/
module

public import Perennial.Spec.time.now_

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : time.Assumptions]

/-- Over the primitive stub `now.impl` (`TrustedCode/time.lean`): the clock extension's reading
(`wp_clockNow`). -/
theorem time.now.wp_proof : time.now.spec (GF := GF) (hG := hG) := by
  intro r
  wp_start
  wp_apply (wp_clockNow r) $$ [$Hpre] as %sec %nsec %mono ⟨%Hn, %Hle, #Hlb'⟩
  wp_end
  iframe Hlb'
  ipureintro; exact ⟨Hn, Hle⟩

end proof

end Perennial
