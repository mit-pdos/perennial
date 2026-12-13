/-
The proof of `unicode/utf8.DecodeRuneInString`.
-/
module

public import Perennial.Spec.unicode.utf8.DecodeRuneInString
public import Perennial.Spec.unicode.utf8.decodeRuneInStringSlow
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

theorem unicode.utf8.DecodeRuneInString.wp_proof
    (wp_decodeRuneInStringSlow : unicode.utf8.decodeRuneInStringSlow.spec (GF := GF) (hG := hG)) :
    unicode.utf8.DecodeRuneInString.spec (GF := GF) (hG := hG) := by
  intro s
  wp_start as #Hpkg
  wp_auto
  wp_if_destruct
  · wp_apply wp_decodeRuneInStringSlow as %r %size %Hsz
    iapply HΦ; ipureintro
    refine ⟨Hsz.1, fun c rest h _ => ?_, Hsz.2⟩
    simp at h
  obtain ⟨c, rest, rfl⟩ := List.exists_cons_of_ne_nil Hif
  wp_auto
  wp_if_destruct
  · iapply HΦ; ipureintro
    refine ⟨Or.inr ⟨List.cons_ne_nil _ _, by word, by simp only [List.length_cons]; word⟩, ?_, ?_⟩
    · intro c' rest' h _
      simp only [List.cons.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨by simp [uint.nat], rfl⟩
    · intro _
      rw [unicode.utf8.decodeRune_ascii c rest (by word)]
      exact ⟨by simp, by word⟩
  · wp_apply wp_decodeRuneInStringSlow as %r %size %Hsz
    iapply HΦ; ipureintro
    refine ⟨Hsz.1, fun c' rest' h hc => ?_, Hsz.2⟩
    simp only [List.cons.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact absurd (by word) Hif

end proof

end Perennial
