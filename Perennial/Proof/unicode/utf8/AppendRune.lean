/-
The proof of `unicode/utf8.AppendRune`.
-/
module

public import Perennial.Spec.unicode.utf8.AppendRune
public import Perennial.Spec.unicode.utf8.appendRuneNonASCII
public import Perennial.Proof.unicode.utf8.Append
public import Perennial.Proof.unicode.utf8.Encode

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

attribute [-instance] go.SliceSemantics.composite_literal_slice

theorem unicode.utf8.AppendRune.wp_proof
    (wp_appendRuneNonASCII : unicode.utf8.appendRuneNonASCII.spec (GF := GF) (hG := hG)) :
    unicode.utf8.AppendRune.spec (GF := GF) (hG := hG) := by
  intro p bs dq r
  wp_start as ⟨Hp, Hcap, %Hdq⟩
  wp_auto
  wp_if_destruct
  · wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %sl ⟨Hsl, -⟩
    wp_auto
    have he : go.runeString (sint.Z r) = [W8 (sint.Z r)] := by
      rw [unicode.utf8.runeString_eq]
      unfold unicode.utf8.encodeNat
      rw [ite_eq_left (by word)]
      congr 1
      word
    wp_apply unicode.utf8.wp_append_bytes p bs dq _ _ _ $$ [Hp Hcap Hsl] as %p' ⟨Hp', Hcap', Hundo⟩
    · iframe; ipureintro; exact Hdq
    rw [he]
    wp_auto
    iapply HΦ
    iframe
  · wp_apply wp_appendRuneNonASCII p bs dq r (by word) $$ [Hp Hcap] as %p' Hp'
    · iframe; ipureintro; exact Hdq
    iapply HΦ
    iexact Hp'

end proof

end Perennial
