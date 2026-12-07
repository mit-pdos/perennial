/-
The proof of `time.Time.addSec`.
-/
module

public import Perennial.Spec.time.Time__addSec
public import Perennial.Spec.time.Time__stripMono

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

theorem time.Time.addSec.wp_proof
    (wp_Time_stripMono : time.Time.stripMono.spec (GF := GF) (hG := hG)) :
    time.Time.addSec.spec (GF := GF) (hG := hG) := by
  intro l tv d
  wp_start as Hl
  wp_auto
  wp_if_destruct
  · have Hnm := Hif
    have h0 : tv.hasMono = false := by simp only [time.Time.hasMono, Hnm]; decide
    wp_if_destruct <;> (try wp_if_destruct) <;>
      (iapply HΦ; isplitl [Hl]; iexact Hl; ipureintro
       refine ⟨fun h => ?_, fun h => ?_⟩
       · simp only [time.Time.hasMono] at h h0; rw [h0] at h; cases h
       · rw [h0] at h; cases h)
  · have Hm := Hif
    have h1 : tv.hasMono = true := by
      simp only [time.Time.hasMono, ne_eq, Hm, not_false_eq_true, decide_true]
    wp_if_destruct
    · wp_if_destruct
      · iapply HΦ; isplitl [Hl]; iexact Hl; ipureintro
        refine ⟨fun _ => ⟨h1, rfl⟩, fun _ _ _ => ?_⟩
        exact time.Time.hasMono_or_flag' _ _ _
      · wp_apply wp_Time_stripMono $$ [$Hl] as Hl
        wp_if_destruct <;> (try wp_if_destruct) <;>
          (iapply HΦ; isplitl [Hl]; iexact Hl; ipureintro
           refine ⟨fun h => ?_, fun _ ha hb => ?_⟩
           · have hs := time.Time.hasMono_stripMonoOf tv
             simp only [time.Time.hasMono] at h hs; rw [hs] at h; cases h
           · exfalso
             have e := time.Time.sint_wallSec_add tv d ha hb
             have : sint.Z (W64 8589934591 : w64) = 8589934591 := by decide
             have : sint.Z (W64 0 : w64) = 0 := by decide
             omega)
    · wp_apply wp_Time_stripMono $$ [$Hl] as Hl
      wp_if_destruct <;> (try wp_if_destruct) <;>
        (iapply HΦ; isplitl [Hl]; iexact Hl; ipureintro
         refine ⟨fun h => ?_, fun _ ha hb => ?_⟩
         · have hs := time.Time.hasMono_stripMonoOf tv
           simp only [time.Time.hasMono] at h hs; rw [hs] at h; cases h
         · exfalso
           have e := time.Time.sint_wallSec_add tv d ha hb
           have : sint.Z (W64 0 : w64) = 0 := by decide
           omega)

end proof

end Perennial
