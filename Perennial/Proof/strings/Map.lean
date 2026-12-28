/-
The proof of `strings.Map`.
-/
module

public import Perennial.Spec.strings.Map
public import Perennial.Spec.strings.Builder__Cap
public import Perennial.Spec.strings.Builder__Grow
public import Perennial.Spec.strings.Builder__String
public import Perennial.Spec.strings.Builder__WriteByte
public import Perennial.Spec.strings.Builder__WriteRune
public import Perennial.Spec.strings.Builder__WriteString
public import Perennial.Spec.unicode.utf8.DecodeRuneInString
public import Perennial.Spec.unicode.utf8.RuneLen
public import Perennial.Proof.strings.BuilderBasics
public import Perennial.Proof.strings.EqualFoldDefs

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : strings.Assumptions]

set_option hygiene false in
/-- The end of the first loop, at the first rune that `f` changes (byte `k`, `w` bytes long): room for the result, `s[:i]` and
the new rune written, `s = s[i+width:]`, `break`. -/
local macro "map_break" : tactic => `(tactic| (
  wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len_maxAddr as %hl
  have hm : maxAddr = 2 ^ 47 := rfl
  wp_apply wp_Grow b_ptr [] _ $$ [Hb] as Hb
  · iframe; ipureintro
    rw [List.length_nil]; word
  rw [ite_eq_left (show 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z (W64 (k : Int)) ∧ sint.Z (W64 (k : Int)) ≤ s.length from
    ⟨by decide, by word, by word⟩)]
  wp_auto
  rw [show List.take (sint.nat (W64 (k : Int)) - 0) (List.drop 0 s) = s.take k by
    rw [show sint.nat (W64 (k : Int)) = k by word, Nat.sub_zero, List.drop_zero]]
  wp_apply wp_WriteString $$ [Hb] as Hb
  · iexact Hb
  have h0 : sint.Z (W32 0) = 0 := rfl
  wp_if_destruct
  rotate_left
  · exfalso; omega
  wp_apply wp_WriteRune $$ [Hb] as Hb
  · iframe Hb
  wp_auto
  wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len_maxAddr as %-
  rw [ite_eq_left (show 0 ≤ sint.Z (W64 (k : Int) + w) ∧ sint.Z (W64 (k : Int) + w) ≤ sint.Z (W64 (s.length : Int)) ∧
    sint.Z (W64 (s.length : Int)) ≤ s.length from ⟨by word, by word, by word⟩)]
  wp_auto
  rw [show List.take (sint.nat (W64 (s.length : Int)) - sint.nat (W64 (k : Int) + w)) (List.drop (sint.nat (W64 (k : Int) + w)) s) =
      s.drop (go.decodeRune s k).2 by
    rw [show sint.nat (W64 (k : Int) + w) = (go.decodeRune s k).2 by word, show sint.nat (W64 (s.length : Int)) = s.length by word,
      List.take_of_length_le (by rw [List.length_drop]; omega)]]
  iapply forRangePostcondition_break
  isplitl []
  · ipureintro; rfl
  iexists _, _
  iframe s mapping Hb HR
  ipureintro
  rw [List.nil_append]
  exact ⟨hsplit, fun h => absurd h (strings.mapRunes_prefix_ne_nil f s k rv)⟩))

set_option hygiene false in
/-- `c, width = utf8.DecodeRuneInString(s[i:])`: `c` again, and `w`, the bytes of the rune at `k`. -/
local macro "map_decode" : tactic => `(tactic| (
  wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len_maxAddr as %hl0
  have hm0 : maxAddr = 2 ^ 47 := rfl
  rw [ite_eq_left (show 0 ≤ sint.Z (W64 (k : Int)) ∧ sint.Z (W64 (k : Int)) ≤ sint.Z (W64 (s.length : Int)) ∧
    sint.Z (W64 (s.length : Int)) ≤ s.length from ⟨by word, by word, by word⟩)]
  wp_auto
  rw [show List.take (sint.nat (W64 (s.length : Int)) - sint.nat (W64 (k : Int))) (List.drop (sint.nat (W64 (k : Int))) s) = s.drop k by
    rw [show sint.nat (W64 (k : Int)) = k by word, show sint.nat (W64 (s.length : Int)) = s.length by word,
      List.take_of_length_le (by rw [List.length_drop]; omega)]]
  wp_apply wp_DecodeRuneInString as %r1 %w ⟨%Hw1, -, %Hd⟩
  have hne : s.drop k ≠ [] := by
    intro h
    have := congrArg List.length h
    rw [List.length_drop, List.length_nil] at this; omega
  obtain ⟨hd1, hd2⟩ := Hd hne
  have hdd := strings.decodeRune_drop s k 0
  rw [Nat.add_zero] at hdd
  have hr1 : rv = r1 := by rw [hd1, hrv, hdd]
  have hw : k + sint.nat w = (go.decodeRune s k).2 := by rw [hd2, hdd]
  have hw0 : 0 ≤ sint.Z w := by
    rcases Hw1 with ⟨h, -⟩ | ⟨-, h, -⟩
    · exact absurd h hne
    · omega
  subst hr1))

theorem strings.Map.wp_proof
    (wp_Cap : strings.Builder.Cap.spec (GF := GF) (hG := hG))
    (wp_Grow : strings.Builder.Grow.spec (GF := GF) (hG := hG))
    (wp_String : strings.Builder.String.spec (GF := GF) (hG := hG))
    (wp_WriteByte : strings.Builder.WriteByte.spec (GF := GF) (hG := hG))
    (wp_WriteRune : strings.Builder.WriteRune.spec (GF := GF) (hG := hG))
    (wp_WriteString : strings.Builder.WriteString.spec (GF := GF) (hG := hG))
    (wp_DecodeRuneInString : unicode.utf8.DecodeRuneInString.spec (GF := GF) (hG := hG))
    (wp_RuneLen : unicode.utf8.RuneLen.spec (GF := GF) (hG := hG)) :
    strings.Map.spec (GF := GF) (hG := hG) := by
  intro s m f R hf
  wp_start as ⟨#Hm, HR⟩
  wp_auto
  ihave Hb := strings.ownBuilder_zero b_ptr $$ b
  wp_bind (App (App (Val string.forRange) _) _)
  -- the first loop: up to the first rune that `f` changes; `pre` is written and `s'` is left to map
  iapply (wp_wand (Φ := fun v => iprop(⌜v = executeVal⌝ ∗ ∃ (s' pre : GoString),
      "s" ∷ s_ptr ↦ s' ∗ "mapping" ∷ mapping_ptr ↦ m ∗ "Hb" ∷ strings.ownBuilder b_ptr pre ∗ "HR" ∷ R ∗
      "%Hpre" ∷ ⌜strings.mapRunes f s = pre ++ strings.mapRunes f s' ∧ (pre = [] → strings.mapRunes f s = s')⌝)))
    $$ [s mapping Hb HR c i]
  · wp_apply (wp_string_for_range_len s _ (fun j => iprop(
        "s" ∷ s_ptr ↦ s ∗ "mapping" ∷ mapping_ptr ↦ m ∗ "Hb" ∷ strings.ownBuilder b_ptr [] ∗ "HR" ∷ R ∗
        "c" ∷ (∃ v : w32, c_ptr ↦ v) ∗ "i" ∷ (∃ v : w64, i_ptr ↦ v) ∗
        "%Hkept" ∷ ⌜∀ e ∈ (go.runes s).take j, strings.runeKept f s e⌝))) $$ [s mapping Hb HR c i]
    · iframe s mapping Hb HR
      isplitl [c]
      · iexists _; iexact c
      isplitl [i]
      · iexists _; iexact i
      ipureintro; simp
    · imodintro
      iintro %j %k %rv %hk %hlen H
      iNamed H
      icases c with ⟨%c0, c⟩
      icases i with ⟨%i0, i⟩
      obtain ⟨hkl, hrv, hsplit⟩ := strings.mapRunes_split f s j k rv hk Hkept
      have hsnd := go.decodeRune_snd s k hkl
      have hval := strings.runes_valid s _ (List.mem_of_getElem? hk)
      simp only at hval
      have hr0 : 0 ≤ sint.Z (f rv) := hf rv (by omega)
      wp_auto
      wp_apply Hm $$ %rv HR as HR
      by_cases hc : f rv = rv ∧ rv ≠ W32 65533
      · -- unchanged, not `U+FFFD`
        rw [_root_.decide_eq_true hc.1]
        wp_auto
        rw [_root_.decide_eq_false hc.2]
        wp_auto
        iapply forRangePostcondition_continue
        iframe s mapping Hb HR
        isplitl [c]
        · iexists _; iexact c
        isplitl [i]
        · iexists _; iexact i
        ipureintro
        exact strings.runeKept_succ hk Hkept hc.1 (fun h => hc.2 h.1)
      by_cases h1 : f rv = rv
      · have h2 : rv = W32 65533 := Classical.byContradiction fun h => hc ⟨h1, h⟩
        rw [_root_.decide_eq_true h1]
        wp_auto
        rw [_root_.decide_eq_true h2]
        wp_auto
        rw [_root_.decide_eq_true h2]
        wp_auto
        map_decode
        by_cases hw1 : w = W64 1
        · -- an invalid sequence
          rw [_root_.decide_eq_true hw1]
          wp_auto
          map_break
        · rw [_root_.decide_eq_false hw1]
          wp_auto
          rw [_root_.decide_eq_true h1]
          wp_auto
          iapply forRangePostcondition_continue
          iframe s mapping Hb HR
          isplitl [c]
          · iexists _; iexact c
          isplitl [i]
          · iexists _; iexact i
          ipureintro
          refine strings.runeKept_succ hk Hkept h1 (fun h => hw1 ?_)
          have h2 := h.2
          word
      · rw [_root_.decide_eq_false h1]
        wp_auto
        by_cases h2 : rv = W32 65533
        · rw [_root_.decide_eq_true h2]
          wp_auto
          map_decode
          by_cases hw1 : w = W64 1
          · rw [_root_.decide_eq_true hw1]
            wp_auto
            map_break
          · rw [_root_.decide_eq_false hw1]
            wp_auto
            rw [_root_.decide_eq_false h1]
            wp_auto
            map_break
        · rw [_root_.decide_eq_false h2]
          wp_auto
          wp_apply wp_RuneLen
          rw [ite_eq_left hval]
          have hwd := strings.decodeRune_width s k hkl (by rw [← hrv]; exact h2)
          rw [← hrv] at hwd
          generalize hwe : W64 ((go.runeString (sint.Z rv)).length : Int) = w
          have hw0 : 0 ≤ sint.Z w := by subst hwe; word
          have hw : k + sint.nat w = (go.decodeRune s k).2 := by subst hwe; word
          map_break
    · iintro H
      iNamed H
      rw [List.take_length] at Hkept
      isplitl []
      · ipureintro; rfl
      iexists s, []
      iframe
      ipureintro
      exact ⟨rfl, fun _ => strings.mapRunes_kept f s Hkept⟩
  iintro %v ⟨%hv, %s', %pre, H⟩
  iNamed H
  subst hv
  obtain ⟨Hpre1, Hpre2⟩ := Hpre
  wp_auto
  wp_apply wp_Cap $$ Hb as %cap ⟨%hcap, Hb⟩
  wp_if_destruct
  · have hp : pre = [] := List.length_eq_zero_iff.1 (by
      have h0 : sint.Z (W64 0) = 0 := rfl
      omega)
    rw [Hpre2 hp]
    iapply HΦ
    iexact HR
  -- the second loop: every rune of `s'`
  wp_apply (wp_string_for_range_len s' _ (fun j => iprop(
      "mapping" ∷ mapping_ptr ↦ m ∗
      "Hb" ∷ strings.ownBuilder b_ptr (pre ++ ((go.runes s').take j).flatMap fun e => go.runeString (sint.Z (f e.2))) ∗
      "HR" ∷ R ∗ "c" ∷ (∃ v : w32, c_ptr ↦ v)))) $$ [mapping Hb HR c]
  · rw [List.take_zero, List.flatMap_nil, List.append_nil]
    iframe mapping Hb HR
    iexists _; iexact c
  · imodintro
    iintro %j %k %rv %hk %hlen H
    iNamed H
    icases c with ⟨%c0, c⟩
    have hv := strings.runes_valid s' _ (List.mem_of_getElem? hk)
    have hr0 : 0 ≤ sint.Z (f rv) := hf rv (by simp only at hv; omega)
    have he : ((go.runes s').take (j + 1)).flatMap (fun e => go.runeString (sint.Z (f e.2))) =
        ((go.runes s').take j).flatMap (fun e => go.runeString (sint.Z (f e.2))) ++ go.runeString (sint.Z (f rv)) := by
      rw [List.take_add_one, hk, Option.toList_some, List.flatMap_append, List.flatMap_singleton]
    have h0 : sint.Z (W32 0) = 0 := rfl
    have h128 : sint.Z (W32 128) = 128 := rfl
    wp_auto
    wp_apply Hm $$ %rv HR as HR
    wp_if_destruct
    · wp_if_destruct
      · wp_apply wp_WriteByte $$ [$Hb] as Hb
        iapply forRangePostcondition_do
        rw [he, ← List.append_assoc, unicode.utf8.runeString_ascii _ hr0 (by omega)]
        iframe mapping Hb HR
        iexists _; iexact c
      · wp_apply wp_WriteRune $$ [$Hb] as Hb
        iapply forRangePostcondition_do
        rw [he, ← List.append_assoc]
        iframe mapping Hb HR
        iexists _; iexact c
    · exfalso; omega
  · iintro H
    iNamed H
    wp_auto
    rw [List.take_length, show (pre ++ (go.runes s').flatMap fun e => go.runeString (sint.Z (f e.2))) =
      strings.mapRunes f s from Hpre1.symm]
    wp_apply wp_String $$ [$Hb] as Hb
    iapply HΦ
    iexact HR

end proof

end Perennial
