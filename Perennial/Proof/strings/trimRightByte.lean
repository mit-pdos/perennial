/-
The proof of `strings.trimRightByte`.
-/
module

public import Perennial.Spec.strings.trimRightByte
public import Perennial.Proof.github_com.mit_pdos.perennial.goose.model.strings.Base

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

theorem strings.trimRightByte.wp_proof :
    strings.trimRightByte.spec (GF := GF) (hG := hG) := by
  intro s c
  wp_start
  wp_auto
  ihave HI : (∃ (s' : GoString), "s" ∷ s_ptr ↦ s' ∗
      "%Hs" ∷ ⌜strings.dropRightWhile (fun b => decide (b = c)) s =
        strings.dropRightWhile (fun b => decide (b = c)) s'⌝ : IProp GF) $$ [s]
  · iexists s; iframe; ipureintro; rfl
  wp_for HI
  wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hl
  wp_if_destruct
  · obtain ⟨t, b, rfl⟩ : ∃ t b, s' = t ++ [b] := by
      rcases List.eq_nil_or_concat s' with h | h
      · exfalso; subst h; revert Hif; simp
      · simpa using h
    have hat : (if 0 ≤ sint.Z (W64 ((t ++ [b]).length : Int) - W64 1) then
        (t ++ [b])[sint.nat (W64 ((t ++ [b]).length : Int) - W64 1)]? else none) = some b := by
      rw [List.length_append, List.length_singleton] at Hl ⊢
      rw [ite_eq_left (by word), show sint.nat (W64 ((t.length + 1 : Nat) : Int) - W64 1) = t.length by word]
      simp
    try wp_auto
    wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %-
    try wp_auto
    rw [hat]
    try simp only []
    try wp_auto
    by_cases hbc : b = c
    · subst hbc
      simp only [decide_true, ↓reduceIte]
      try wp_auto
      wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %-
      try wp_auto
      rw [List.length_append, List.length_singleton] at Hl ⊢
      rw [ite_eq_left (by word)]
      rw [show sint.nat (W64 ((t.length + 1 : Nat) : Int) - W64 1) = t.length by word]
      simp only [Nat.sub_zero, List.drop_zero, List.take_left]
      try wp_auto
      wp_for_post
      iframe
      iexists t
      iframe
      ipureintro
      rw [Hs, strings.dropRightWhile_concat_pos _ _ _ (by simp)]
    · simp only [hbc, decide_false, Bool.false_eq_true, ↓reduceIte]
      try simp only [_root_.decide_true, ↓reduceIte]
      try wp_auto
      rw [decide_eq_false (fun h : (#false : val) = #true => absurd (go.intoVal_inj h) (by decide))]
      simp only [Bool.false_eq_true, ↓reduceIte]
      try wp_auto
      rw [Hs, strings.dropRightWhile_concat_neg _ _ _ (by simpa using hbc)]
      iapply HΦ
      itrivial
  · have Hnil : s' = [] := List.eq_nil_of_length_eq_zero (by revert Hif; word)
    subst Hnil
    rw [Hs, strings.dropRightWhile_nil]
    iapply HΦ
    itrivial

end proof

end Perennial
