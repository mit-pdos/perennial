/-
The proof of `unicode/utf8.DecodeRune`.
-/
module

public import Perennial.Spec.unicode.utf8.DecodeRune
public import Perennial.Spec.unicode.utf8.decodeRuneSlow
public import Perennial.Proof.unicode.utf8.Decode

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

theorem unicode.utf8.DecodeRune.wp_proof
    (wp_decodeRuneSlow : unicode.utf8.decodeRuneSlow.spec (GF := GF) (hG := hG)) :
    unicode.utf8.DecodeRune.spec (GF := GF) (hG := hG) := by
  intro p bs dq
  wp_start as Hp
  ihave %Hlen := ownSlice_len $$ Hp
  wp_auto
  -- the loop runs at most once: it returns an ASCII first byte, or stops
  ihave HI : (∃ b0 : w8, "i" ∷ i_ptr ↦ W64 0 ∗ "b" ∷ b_ptr ↦ b0 ∗ "Hp" ∷ p ↦*{dq} bs : IProp GF) $$ [i b Hp]
  · iexists _; iframe
  wp_for HI
  wp_if_destruct
  · obtain ⟨c, rest, rfl⟩ : ∃ c rest, bs = c :: rest := by
      cases bs with
      | nil => exfalso; simp only [List.length_nil] at Hlen; word
      | cons c rest => exact ⟨c, rest, rfl⟩
    rw [ite_eq_left (show 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z p.len from ⟨by decide, by word⟩)]
    wp_apply wp_load_slice_index p (sint.Z (W64 0)) _ dq c (by decide) $$ [Hp] as Hp
    · iframe Hp; ipureintro; rfl
    try wp_auto
    wp_if_destruct
    · wp_for_post
      iapply HΦ
      iframe Hp
      ipureintro
      refine ⟨Or.inr ⟨List.cons_ne_nil _ _, by word, by simp only [List.length_cons]; word⟩, fun _ => ?_⟩
      rw [unicode.utf8.decodeRune_ascii c rest (by word)]
      exact ⟨by simp, by word⟩
    · wp_for_post
      wp_apply wp_decodeRuneSlow p _ dq $$ [$Hp] as %r %size ⟨Hp, %Hsz⟩
      iapply HΦ
      iframe Hp
      ipureintro; exact Hsz
  · try wp_auto
    wp_apply wp_decodeRuneSlow p _ dq $$ [$Hp] as %r %size ⟨Hp, %Hsz⟩
    iapply HΦ
    iframe Hp
    ipureintro; exact Hsz

end proof

end Perennial
