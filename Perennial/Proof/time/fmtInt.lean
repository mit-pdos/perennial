/-
The proof of `time.fmtInt`. The loop writes the digits from the last: what is left to write (`time.digitsOf`) and the
bytes written are together the decimal form.
-/
module

public import Perennial.Spec.time.fmtInt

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

theorem time.fmtInt.wp_proof : time.fmtInt.spec (GF := GF) (hG := hG) := by
  intro a xs v hroom
  wp_start as Ha
  ihave %Hal := ownSlice_len _ _ _ $$ Ha
  obtain ⟨Hal, Hal0⟩ := Hal
  wp_auto
  wp_if_destruct
  · -- `v = 0`: one `0`
    have ht : time.natText (uint.nat (W64 0)) = [W8 48] := time.natText_lt10 (n := 0) (by decide)
    rw [ht] at hroom ⊢
    simp only [List.length_singleton] at hroom ⊢
    have hl1 : 0 ≤ sint.Z (a.len - W64 1) ∧ sint.Z (a.len - W64 1) < sint.Z a.len := by
      constructor <;> word
    rw [ite_eq_left hl1]
    obtain ⟨v0, hv0⟩ : ∃ v, xs[(sint.Z (a.len - W64 1)).toNat]? = some v :=
      ⟨_, List.getElem?_eq_getElem (by word)⟩
    icases ownSlice_elem_acc (V := w8) (sint.Z (a.len - W64 1)) v0 a _ _ hl1.1 hv0 $$ Ha with ⟨H0, Ha⟩
    wp_auto
    ihave Ha := Ha $$ H0
    iapply HΦ
    iframe Ha
    ipureintro
    refine ⟨by simp, by word, ?_⟩
    rw [time.drop_set_pred _ (by word), List.drop_eq_nil_of_le (by word)]
  · -- the digits, from the last
    have hv0 : uint.nat v ≠ 0 := by
      intro h; exact Hif (by word)
    ihave IH : iprop(∃ (w vc : w64) (ys : List w8), "w" ∷ w_ptr ↦ w ∗ "v" ∷ v_ptr ↦ vc ∗
        "Ha" ∷ a ↦* ys ∗
        "%Hi" ∷ ⌜ys.length = xs.length ∧ 0 ≤ sint.Z w ∧ sint.Z w ≤ xs.length ∧
          time.digitsOf (uint.nat vc) ++ ys.drop (sint.nat w) = time.natText (uint.nat v)⌝) $$ [w v Ha]
    · iexists a.len, v, xs
      iframe
      ipureintro
      refine ⟨rfl, by word, by word, ?_⟩
      rw [List.drop_eq_nil_of_le (by word), List.append_nil]
      unfold time.digitsOf; rw [ite_eq_right hv0]
    wp_for IH
    wp_if_destruct
    · -- `vc > 0`: a digit at `w - 1`
      obtain ⟨hys, hw0, hwl, hd⟩ := Hi
      have hlen := congrArg List.length hd
      rw [List.length_append, List.length_drop] at hlen
      have hvpos : 0 < uint.nat vc := by word
      have hs := time.digitsOf_step hvpos (by word)
      have hs' := congrArg List.length hs
      rw [List.length_append, List.length_singleton] at hs'
      have hl1 : 0 ≤ sint.Z (w - W64 1) ∧ sint.Z (w - W64 1) < sint.Z a.len := by
        constructor <;> word
      rw [ite_eq_left hl1]
      obtain ⟨v0, hv0⟩ : ∃ v, ys[(sint.Z (w - W64 1)).toNat]? = some v :=
        ⟨_, List.getElem?_eq_getElem (by word)⟩
      icases ownSlice_elem_acc (V := w8) (sint.Z (w - W64 1)) v0 a _ _ hl1.1 hv0 $$ Ha with ⟨H0, Ha⟩
      wp_auto
      ihave Ha := Ha $$ H0
      wp_for_post
      iframe
      iexists (w - W64 1), (vc / W64 10), _
      iframe
      ipureintro
      refine ⟨by simp [hys], by word, by word, ?_⟩
      rw [time.drop_set_pred _ (by word), show (sint.Z (w - W64 1)).toNat + 1 = sint.nat w by word, ← hd, hs,
        show uint.nat (vc / W64 10) = uint.nat vc / 10 by word, List.append_assoc, List.singleton_append]
      congr 2
      word
    · -- done
      obtain ⟨hys, hw0, hwl, hd⟩ := Hi
      have hlen := congrArg List.length hd
      rw [List.length_append, List.length_drop] at hlen
      have h0 : uint.nat vc = 0 := by word
      rw [h0] at hd hlen
      change ys.drop (sint.nat w) = _ at hd
      change 0 + _ = _ at hlen
      iapply HΦ
      iframe Ha
      ipureintro; exact ⟨hys, by word, hd⟩

end proof

end Perennial
