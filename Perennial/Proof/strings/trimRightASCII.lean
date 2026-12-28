/-
The proof of `strings.trimRightASCII`.
-/
module

public import Perennial.Spec.strings.trimRightASCII
public import Perennial.Spec.strings.asciiSet__contains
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

theorem strings.trimRightASCII.wp_proof
    (wp_contains : strings.asciiSet.contains.spec (GF := GF) (hG := hG)) :
    strings.trimRightASCII.spec (GF := GF) (hG := hG) := by
  intro s aset v dq
  wp_start as Has
  wp_auto
  irename «as» => Hasp
  ihave HI : (∃ (s' : GoString), "s" ∷ s_ptr ↦ s' ∗
      "%Hs" ∷ ⌜strings.dropRightWhile (strings.asciiSetHas v) s =
        strings.dropRightWhile (strings.asciiSetHas v) s'⌝ : IProp GF) $$ [s]
  · iexists s; iframe; ipureintro; rfl
  wp_for HI
  wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hl
  wp_if_destruct
  · simp only [intoVal_eq_iff, decide_eq_true_eq] at Hif
    obtain ⟨t, b, rfl⟩ : ∃ t b, s' = t ++ [b] := by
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
    wp_apply wp_contains $$ Has as Has
    by_cases hb : strings.asciiSetHas v b = true
    · rw [hb]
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
      rw [Hs, strings.dropRightWhile_concat_pos _ _ _ hb]
    · rw [Bool.eq_false_iff.2 hb]
      try wp_auto
      wp_for_post
      try wp_auto
      rw [Hs, strings.dropRightWhile_concat_neg _ _ _ hb]
      iapply HΦ
      iframe
  · simp only [intoVal_eq_iff, decide_eq_true_eq] at Hif
    have Hnil : s' = [] := List.eq_nil_of_length_eq_zero (by revert Hif; word)
    subst Hnil
    simp only [Hif, decide_false, Bool.false_eq_true, ↓reduceIte]
    try wp_auto
    rw [Hs, strings.dropRightWhile_nil]
    iapply HΦ
    iframe

end proof

end Perennial
