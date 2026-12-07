/-
The proof of `time.Now`.
-/
module

public import Perennial.Spec.time.Now
public import Perennial.Spec.time.runtimeNow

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

theorem time.Now.wp_proof
    (wp_runtimeNow : time.runtimeNow.spec (GF := GF) (hG := hG)) :
    time.Now.spec (GF := GF) (hG := hG) := by
  intro r
  wp_start as #Hlb
  ihave #Hi := isInit_access $$ Hpkg
  icases Hi with ⟨⟨%sn, #Hsn⟩, ⟨%loc, #Hloc⟩, -⟩
  wp_auto
  wp_apply (wp_runtimeNow r) $$ [$Hlb] as %sec %nsec %mono ⟨%Hn, %Hle, #Hlb'⟩
  repeat' (first | wp_if_destruct | wp_auto)
  all_goals wp_end
  · iexists sec, (W64 0), sn
    iframe Hlb' Hsn
    ipureintro
    refine ⟨Hle, fun h => ?_, fun h => absurd rfl h⟩
    rw [time.Time.hasMono_small_wall _ Hn.1 (by omega)] at h; cases h
  · iexists sec, mono, sn
    iframe Hlb' Hsn
    ipureintro
    exact ⟨Hle, fun _ => rfl, fun _ _ => time.Time.hasMono_or_flag _ _ _ _⟩
  · iexists sec, mono, sn
    iframe Hlb' Hsn
    ipureintro
    refine ⟨Hle, fun h => ?_, fun _ hw => absurd (time.wallMonoWindow_shift hw) Hif⟩
    rw [time.Time.hasMono_small_wall _ Hn.1 (by omega)] at h; cases h

end proof

end Perennial
