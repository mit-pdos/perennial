/-
The proof of `unicode/utf8.DecodeLastRuneInString`.
-/
module

public import Perennial.Spec.unicode.utf8.DecodeLastRuneInString
public import Perennial.Spec.unicode.utf8.DecodeRuneInString
public import Perennial.Spec.unicode.utf8.RuneStart
public import Perennial.Golang.Theory.MinMax

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : unicode.utf8.Assumptions]

set_option hygiene false in
/-- The end of the proof, once the scan's index `k` is known (`scan_last` at `m`, its value). -/
local macro "decode_at_scan" : tactic => `(tactic| (
  rw [ite_eq_left ⟨by omega, by omega, by omega⟩]
  wp_auto
  wp_apply wp_DecodeRuneInString as %r %size %Hsz
  have hkm : sint.nat k = m := by
    show (sint.Z k).toNat = m
    omega
  try rw [hkm] at Hsz
  rw [List.take_of_length_le (by rw [List.length_drop, hZn]; omega)] at Hsz
  have hne' : s.drop m ≠ [] := fun h => by
    have := congrArg List.length h; rw [List.length_drop] at this; simp at this; omega
  have hsz := (Hsz.2.2 hne').2
  have hr := (Hsz.2.2 hne').1
  have hd := go.decodeRune_drop s m
  have hs := go.decodeRune_snd s m (by omega)
  have he : (go.decodeRune s m).2 = m + sint.nat size := by rw [hd, hsz]
  have hr' : (go.decodeRune s m).1 = r := by rw [hd, hr]
  have hs0 : 1 ≤ sint.Z size := by
    have := Hsz.1
    unfold unicode.utf8.decodeWidthOk at this
    rcases this with h | h
    · exact absurd h.1 hne'
    · omega
  have hsn : ((sint.nat size : Nat) : Int) = sint.Z size := Int.toNat_of_nonneg (by
    show 0 ≤ sint.Z size
    omega)
  have hsum : sint.Z (k + size) = ((go.decodeRune s m).2 : Int) := by word
  wp_if_destruct
  · have hw : (go.decodeRune s m).2 = s.length := by rw [Hif] at hsum; omega
    iapply HΦ
    ipureintro
    refine ⟨fun h => absurd h hne, fun _ => ⟨hs0, by omega, ?_⟩⟩
    rw [show s.length - sint.nat size = m by omega, ← hr']
    exact hF.1 hw
  · have hw : (go.decodeRune s m).2 ≠ s.length := fun h => Hif (by
      apply BitVec.eq_of_toInt_eq
      show sint.Z _ = sint.Z _
      omega)
    iapply HΦ
    ipureintro
    exact ⟨fun h => absurd h hne, fun _ => ⟨by decide, by rw [show sint.Z (W64 1) = 1 from rfl]; omega,
      hF.2 hw⟩⟩))

theorem unicode.utf8.DecodeLastRuneInString.wp_proof
    (wp_RuneStart : unicode.utf8.RuneStart.spec (GF := GF) (hG := hG))
    (wp_DecodeRuneInString : unicode.utf8.DecodeRuneInString.spec (GF := GF) (hG := hG)) :
    unicode.utf8.DecodeLastRuneInString.spec (GF := GF) (hG := hG) := by
  intro s
  wp_start as #Hpkg
  wp_auto
  wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hl
  wp_if_destruct
  · have hs : s = [] := List.eq_nil_of_length_eq_zero (by word)
    iapply HΦ
    ipureintro
    exact ⟨fun _ => ⟨rfl, rfl⟩, fun h => absurd hs h⟩
  have hl0 : 0 < s.length := by
    rcases Nat.eq_zero_or_pos s.length with h | h
    · exfalso; apply Hif; rw [h]; rfl
    · exact h
  have hne : s ≠ [] := fun h => by rw [h] at hl0; exact absurd hl0 (Nat.lt_irrefl 0)
  have hZ : sint.Z (W64 (s.length : Int)) = s.length := by word
  have hZn : sint.nat (W64 (s.length : Int)) = s.length := by word
  have hZ1 : sint.Z (W64 (s.length : Int) - W64 1) = (s.length : Int) - 1 := by word
  have hn1 : sint.nat (W64 (s.length : Int) - W64 1) = s.length - 1 := by word
  obtain ⟨b, hb', hs⟩ : ∃ b, s[s.length - 1]? = some b ∧ s = s.take (s.length - 1) ++ [b] := by
    have hl1 : s.length - 1 < s.length := by omega
    refine ⟨s[s.length - 1], List.getElem?_eq_getElem hl1, ?_⟩
    have := List.take_append_drop (s.length - 1) s
    rw [List.drop_eq_getElem_cons hl1, List.drop_of_length_le (by omega)] at this
    exact this.symm
  rw [ite_eq_left (by omega), hn1, hb']
  wp_auto
  have hbZ : sint.Z (W32 (uint.Z b)) = b.toNat := by word
  have h128 : sint.Z (W32 128) = 128 := rfl
  have h1 : sint.nat (W64 1) = 1 := rfl
  wp_if_destruct
  · -- the last byte is ASCII
    iapply HΦ
    ipureintro
    refine ⟨fun h => absurd h hne, fun _ => ⟨by decide, by rw [show sint.Z (W64 1) = 1 from rfl]; omega, ?_⟩⟩
    rw [h1]
    have hlt : (s.take (s.length - 1)).length = s.length - 1 := by rw [List.length_take]; omega
    have := go.runes_concat_ascii (s.take (s.length - 1)) b (by omega)
    rwa [← hs, hlt] at this
  have hb128 : 128 ≤ b.toNat := by omega
  wp_apply wp_max_int
  generalize hL : (if sint.Z (W64 0) < sint.Z (W64 (s.length : Int) - W64 4) then
    W64 (s.length : Int) - W64 4 else W64 0) = L
  have hLZ : sint.Z L = if s.length ≤ 4 then 0 else (s.length : Int) - 4 := by
    have h0 : sint.Z (W64 0) = 0 := rfl
    have h4 : sint.Z (W64 (s.length : Int) - W64 4) = (s.length : Int) - 4 := by word
    rw [← hL, h0, h4]
    split <;> split <;> omega
  irename : (end_ptr ↦ W64 (s.length : Int) : IProp GF) => Hend
  ihave IH : iprop(∃ (k : w64), "start" ∷ start_ptr ↦ k ∗
      "%Hk" ∷ ⌜(s.length : Int) - 5 ≤ sint.Z k ∧ -1 ≤ sint.Z k ∧ sint.Z k + 1 < s.length ∧
        ∀ i : Nat, sint.Z k < i → i + 1 < s.length → ∀ c, s[i]? = some c → unicode.utf8.isCont c⌝) $$ [start]
  · iexists _
    iframe
    ipureintro
    have : sint.Z (W64 (s.length : Int) - W64 1 - W64 1) = (s.length : Int) - 2 := by
      generalize W64 (s.length : Int) - W64 1 = z at hZ1 ⊢
      word
    refine ⟨by omega, by omega, by omega, fun i hi hi' => by omega⟩
  wp_for IH
  obtain ⟨Hk5, Hk0, Hkl, Hkc⟩ := Hk
  have h0 : sint.Z (W64 0) = 0 := rfl
  -- the scan ends at `k`, the first non-continuation byte scanning back from the last one, or below `lim`
  wp_if_destruct
  · -- an iteration
    have hk0 : 0 ≤ sint.Z k := by split at hLZ <;> omega
    have hkn : ((sint.nat k : Nat) : Int) = sint.Z k := Int.toNat_of_nonneg hk0
    have hklt : sint.nat k < s.length := by omega
    obtain ⟨c, hc'⟩ : ∃ c, s[sint.nat k]? = some c := ⟨_, List.getElem?_eq_getElem hklt⟩
    rw [ite_eq_left (by omega), hc']
    wp_auto
    wp_apply wp_RuneStart
    wp_if_destruct
    · -- a continuation byte: go on
      have hst : unicode.utf8.isCont c := by simpa using Hif
      wp_for_post
      have hk1 : sint.Z (k - W64 1) = sint.Z k - 1 := by word
      iframe
      iexists _
      iframe
      ipureintro
      rw [hk1]
      refine ⟨by split at hLZ <;> omega, by omega, by omega, fun i hi hi' d hd => ?_⟩
      by_cases h : i = sint.nat k
      · subst h; rw [hc'] at hd; cases hd; exact hst
      · exact Hkc i (by omega) hi' d hd
    · -- `break` at a byte that starts a rune
      have hst : ¬ unicode.utf8.isCont c := by simpa using Hif
      wp_for_post
      have hF := go.scan_last s b (sint.nat k) hb' hb128 (Or.inl ⟨by omega, fun d hd => by
        rw [hc'] at hd; cases hd; exact hst, fun i hi hi' => Hkc i (by omega) hi'⟩)
      wp_if_destruct
      · exfalso; omega
      generalize sint.nat k = m at hkn hF hklt
      decode_at_scan
  · -- no such byte in the last four
    have hall : ∀ i : Nat, s.length ≤ i + 4 → i + 1 < s.length → ∀ c, s[i]? = some c →
        unicode.utf8.isCont c := fun i hi hi' => Hkc i (by split at hLZ <;> omega) hi'
    wp_if_destruct
    · have hF := go.scan_last s b 0 hb' hb128 (Or.inr ⟨hall, Or.inr ⟨rfl, by split at hLZ <;> omega⟩⟩)
      have hkn : ((0 : Nat) : Int) = sint.Z (W64 0) := rfl
      generalize hz : W64 0 = k at hkn ⊢
      generalize 0 = m at hkn hF hl0
      decode_at_scan
    · have hkn : ((sint.nat k : Nat) : Int) = sint.Z k := Int.toNat_of_nonneg (by
        show 0 ≤ sint.Z k
        omega)
      have hF := go.scan_last s b (sint.nat k) hb' hb128 (Or.inr ⟨hall, Or.inl (by
        split at hLZ <;> omega)⟩)
      have hklt : sint.nat k < s.length := by omega
      generalize sint.nat k = m at hkn hF hklt
      decode_at_scan

end proof

end Perennial
