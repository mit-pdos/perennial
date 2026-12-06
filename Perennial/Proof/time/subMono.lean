/-
The proof of `time.subMono`.
-/
module

public import Perennial.Spec.time.subMono

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : time.Assumptions]

theorem time.subMono.wp_proof :
    time.subMono.spec (GF := GF) (hG := hG) := by
  intro t u
  wp_start
  wp_auto
  repeat' wp_if_destruct
  all_goals (try simp only [time.minDuration, time.maxDuration])
  all_goals ((try wp_auto); wp_end)
  all_goals
    ipureintro
    have hz : sint.Z (W64 0 : w64) = 0 := by decide
    simp only [hz] at *
    unfold time.subMonoOf
    split <;> (try split) <;> first | rfl | (exfalso; omega)

end proof

end Perennial
