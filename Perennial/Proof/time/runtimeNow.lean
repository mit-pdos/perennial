/-
The proof of `time.runtimeNow`.
-/
module

public import Perennial.Spec.time.runtimeNow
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

theorem time.runtimeNow.wp_proof
    (wp_now : time.now.spec (GF := GF) (hG := hG)) :
    time.runtimeNow.spec (GF := GF) (hG := hG) := by
  intro r
  wp_start
  wp_auto
  wp_apply (wp_now r) $$ [$Hpre] as %sec %nsec %mono ⟨%Hn, %Hle, #Hlb'⟩
  wp_end
  iframe Hlb'
  ipureintro; exact ⟨Hn, Hle⟩

end proof

end Perennial
