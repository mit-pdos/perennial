/-
The proof of `time.Time.Add`.
-/
module

public import Perennial.Spec.time.Time__Add
public import Perennial.Spec.time.Time__nsec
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

set_option maxHeartbeats 1600000 in
theorem time.Time.Add.wp_proof
    (wp_Time_nsec : time.Time.nsec.spec (GF := GF) (hG := hG))
    (wp_Time_addSec : time.Time.addSec.spec (GF := GF) (hG := hG))
    (wp_Time_stripMono : time.Time.stripMono.spec (GF := GF) (hG := hG)) :
    time.Time.Add.spec (GF := GF) (hG := hG) := by
  intro t d
  wp_start
  wp_auto
  wp_apply wp_Time_nsec $$ [$t] as t
  have hns := time.Time.nsecOf_range t
  have hsr := time.srem_second_bound d
  wp_if_destruct
  · have hn : 0 ≤ sint.Z (t.nsecOf + W32 (sint.Z (BitVec.srem d (W64 1000000000))) - W32 1000000000) ∧ sint.Z (t.nsecOf + W32 (sint.Z (BitVec.srem d (W64 1000000000))) - W32 1000000000) < 2 ^ 30 := by word
    wp_apply wp_Time_addSec $$ [$t] as %tv' ⟨t, %Ha1, %Ha2, %Ha3⟩
    rw [time.Time.hasMono_setNsec t _ hn.1 hn.2] at Ha1 Ha2
    rw [time.Time.secOf_setNsec t _ hn.1 hn.2, time.Time.nsecOf_setNsec t _ hn.1 hn.2] at Ha3
    rw [time.Time.wallSec_setNsec t _ hn.1 hn.2] at Ha2
    simp only at Ha1
    repeat' (first | wp_if_destruct | wp_apply wp_Time_stripMono $$ [$t] as t)
    all_goals
      iapply HΦ; ipureintro
      refine ⟨fun hm => ?_, fun h' => ?_, fun hnv => ?_⟩
      rotate_left
      · first
        | (rw [time.Time.hasMono_stripMonoOf] at h'; cases h')
        | exact (Ha1 h').1
      · first
        | rw [time.Time.secOf_stripMonoOf, time.Time.nsecOf_stripMonoOf]
        | rw [time.Time.secOf_setExt
            (decide_eq_true ‹¬tv'.wall' &&& W64 9223372036854775808 = W64 0›),
            time.Time.nsecOf_setExt tv']
        | skip
        rw [Ha3.1, Ha3.2]
        have hdr := time.sdiv_srem_second d
        refine ⟨congrArg time.satSec ?_, ?_⟩ <;> word
      have hw := time.Time.wallSec_lt t
      refine ⟨fun h => ?_, fun hok => ?_⟩
      · first
        | (rw [time.Time.hasMono_stripMonoOf] at h; cases h)
        | (simp only [time.Time.hasMono, Hif, ne_eq, not_true_eq_false, decide_false,
            Bool.false_eq_true] at h; done)
        | (have h' : tv'.hasMono = true := h
           obtain ⟨-, he⟩ := Ha1 h'
           show tv'.ext' + d = t.ext' + d
           rw [he])
      · unfold time.Time.addMonoOk at hok
        have hm' : tv'.hasMono = true := Ha2 hm (by word) (by word)
        first
        | exact hm'
        | (exfalso
           obtain ⟨-, he⟩ := Ha1 hm'
           simp only [he] at *
           word)
  · wp_if_destruct
    · have hn : 0 ≤ sint.Z (t.nsecOf + W32 (sint.Z (BitVec.srem d (W64 1000000000))) + W32 1000000000) ∧ sint.Z (t.nsecOf + W32 (sint.Z (BitVec.srem d (W64 1000000000))) + W32 1000000000) < 2 ^ 30 := by word
      wp_apply wp_Time_addSec $$ [$t] as %tv' ⟨t, %Ha1, %Ha2, %Ha3⟩
      rw [time.Time.hasMono_setNsec t _ hn.1 hn.2] at Ha1 Ha2
      rw [time.Time.secOf_setNsec t _ hn.1 hn.2, time.Time.nsecOf_setNsec t _ hn.1 hn.2] at Ha3
      rw [time.Time.wallSec_setNsec t _ hn.1 hn.2] at Ha2
      simp only at Ha1
      repeat' (first | wp_if_destruct | wp_apply wp_Time_stripMono $$ [$t] as t)
      all_goals
        iapply HΦ; ipureintro
        refine ⟨fun hm => ?_, fun h' => ?_, fun hnv => ?_⟩
        rotate_left
        · first
          | (rw [time.Time.hasMono_stripMonoOf] at h'; cases h')
          | exact (Ha1 h').1
        · first
          | rw [time.Time.secOf_stripMonoOf, time.Time.nsecOf_stripMonoOf]
          | rw [time.Time.secOf_setExt
              (decide_eq_true ‹¬tv'.wall' &&& W64 9223372036854775808 = W64 0›),
              time.Time.nsecOf_setExt tv']
          | skip
          rw [Ha3.1, Ha3.2]
          have hdr := time.sdiv_srem_second d
          refine ⟨congrArg time.satSec ?_, ?_⟩ <;> word
        have hw := time.Time.wallSec_lt t
        refine ⟨fun h => ?_, fun hok => ?_⟩
        · first
          | (rw [time.Time.hasMono_stripMonoOf] at h; cases h)
          | (simp only [time.Time.hasMono, Hif, ne_eq, not_true_eq_false, decide_false,
              Bool.false_eq_true] at h; done)
          | (have h' : tv'.hasMono = true := h
             obtain ⟨-, he⟩ := Ha1 h'
             show tv'.ext' + d = t.ext' + d
             rw [he])
        · unfold time.Time.addMonoOk at hok
          have hm' : tv'.hasMono = true := Ha2 hm (by word) (by word)
          first
          | exact hm'
          | (exfalso
             obtain ⟨-, he⟩ := Ha1 hm'
             simp only [he] at *
             word)
    · have hn : 0 ≤ sint.Z (t.nsecOf + W32 (sint.Z (BitVec.srem d (W64 1000000000)))) ∧ sint.Z (t.nsecOf + W32 (sint.Z (BitVec.srem d (W64 1000000000)))) < 2 ^ 30 := by word
      wp_apply wp_Time_addSec $$ [$t] as %tv' ⟨t, %Ha1, %Ha2, %Ha3⟩
      rw [time.Time.hasMono_setNsec t _ hn.1 hn.2] at Ha1 Ha2
      rw [time.Time.secOf_setNsec t _ hn.1 hn.2, time.Time.nsecOf_setNsec t _ hn.1 hn.2] at Ha3
      rw [time.Time.wallSec_setNsec t _ hn.1 hn.2] at Ha2
      simp only at Ha1
      repeat' (first | wp_if_destruct | wp_apply wp_Time_stripMono $$ [$t] as t)
      all_goals
        iapply HΦ; ipureintro
        refine ⟨fun hm => ?_, fun h' => ?_, fun hnv => ?_⟩
        rotate_left
        · first
          | (rw [time.Time.hasMono_stripMonoOf] at h'; cases h')
          | exact (Ha1 h').1
        · first
          | rw [time.Time.secOf_stripMonoOf, time.Time.nsecOf_stripMonoOf]
          | rw [time.Time.secOf_setExt
              (decide_eq_true ‹¬tv'.wall' &&& W64 9223372036854775808 = W64 0›),
              time.Time.nsecOf_setExt tv']
          | skip
          rw [Ha3.1, Ha3.2]
          have hdr := time.sdiv_srem_second d
          refine ⟨congrArg time.satSec ?_, ?_⟩ <;> word
        have hw := time.Time.wallSec_lt t
        refine ⟨fun h => ?_, fun hok => ?_⟩
        · first
          | (rw [time.Time.hasMono_stripMonoOf] at h; cases h)
          | (simp only [time.Time.hasMono, Hif, ne_eq, not_true_eq_false, decide_false,
              Bool.false_eq_true] at h; done)
          | (have h' : tv'.hasMono = true := h
             obtain ⟨-, he⟩ := Ha1 h'
             show tv'.ext' + d = t.ext' + d
             rw [he])
        · unfold time.Time.addMonoOk at hok
          have hm' : tv'.hasMono = true := Ha2 hm (by word) (by word)
          first
          | exact hm'
          | (exfalso
             obtain ⟨-, he⟩ := Ha1 hm'
             simp only [he] at *
             word)

end proof

end Perennial
