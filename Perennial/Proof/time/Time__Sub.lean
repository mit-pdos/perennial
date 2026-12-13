/-
The proof of `time.Time.Sub`.
-/
module

public import Perennial.Spec.time.Time__Sub
public import Perennial.Spec.time.Time__sec
public import Perennial.Spec.time.Time__nsec
public import Perennial.Spec.time.Time__Add
public import Perennial.Spec.time.Time__Equal
public import Perennial.Spec.time.Time__Before
public import Perennial.Spec.time.subMono
public import Perennial.Proof.time.PtrMethods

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

/-- Uses the methods of `*Time` lifted from `Add` and `Before` (`PtrMethods.lean`). -/
theorem time.Time.Sub.wp_proof
    (wp_Time_sec : time.Time.sec.spec (GF := GF) (hG := hG))
    (wp_Time_nsec : time.Time.nsec.spec (GF := GF) (hG := hG))
    (wp_Time_Add : time.Time.Add.spec (GF := GF) (hG := hG))
    (wp_Time_Equal : time.Time.Equal.spec (GF := GF) (hG := hG))
    (wp_Time_Before : time.Time.Before.spec (GF := GF) (hG := hG))
    (wp_subMono : time.subMono.spec (GF := GF) (hG := hG)) :
    time.Time.Sub.spec (GF := GF) (hG := hG) := by
  intro t u
  wp_start
  wp_auto
  wp_if_destruct
  · have Hnm := Hif
    have hb := time.Time.hasMono_and_false Hnm
    wp_apply wp_Time_sec $$ [$t] as t
    wp_apply wp_Time_sec $$ [$u] as u
    wp_apply wp_Time_nsec $$ [$t] as t
    wp_apply wp_Time_nsec $$ [$u] as u
    wp_apply Time.wp_ptr_Add_post_of wp_Time_Add $$ [$u] as %u' ⟨u, %Hu'⟩
    wp_apply wp_Time_Equal
    wp_if_destruct
    · wp_end
      ipureintro
      refine ⟨fun h => (by rw [hb] at h; cases h), fun _ hnt hnu => ?_⟩
      exact (Time.sub_wall rfl hb Hu'.2.1 hnt hnu (Hu'.2.2 hnu)).1 Hif
    · wp_apply Time.wp_ptr_Before_post_of wp_Time_Before $$ [$t] as t
      wp_if_destruct <;> (try simp only [time.minDuration, time.maxDuration]) <;> wp_auto <;> wp_end
      all_goals
        ipureintro
        refine ⟨fun h => (by rw [hb] at h; cases h), fun _ hnt hnu => ?_⟩
        have H := Time.sub_wall rfl hb Hu'.2.1 hnt hnu (Hu'.2.2 hnu)
        first
        | exact H.2.1 ‹¬true = u'.equal t› Hif
        | exact H.2.2 ‹¬true = u'.equal t› Hif
  · wp_apply wp_subMono as %d %Hd
    wp_end
    ipureintro
    exact ⟨fun _ => Hd, fun h => by rw [time.Time.hasMono_and_true Hif] at h; cases h⟩

end proof

end Perennial
