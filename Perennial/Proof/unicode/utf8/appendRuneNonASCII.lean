/-
The proof of `unicode/utf8.appendRuneNonASCII`.
-/
module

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

theorem unicode.utf8.appendRuneNonASCII.wp_proof :
    unicode.utf8.appendRuneNonASCII.spec (GF := GF) (hG := hG) := by
  intro p bs dq r hr
  wp_start as ⟨Hp, Hcap, %Hdq⟩
  rw [unicode.utf8.runeString_eq]
  wp_auto
  repeat' (first | wp_if_destruct | wp_auto)
  all_goals (
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %sl ⟨Hsl, -⟩
    wp_auto
    wp_apply unicode.utf8.wp_append_bytes p bs dq _ _ _ $$ [Hp Hcap Hsl] as %p' ⟨Hp', Hcap', Hundo⟩
    · iframe; ipureintro; exact Hdq)
  all_goals (
    simp only [show sint.nat (W64 (0 + 1)) = 1 from rfl, show sint.nat (W64 (0 + 1 + 1)) = 2 from rfl,
      show sint.nat (W64 (0 + 1 + 1 + 1)) = 3 from rfl, List.set_cons_succ, List.set_cons_zero]
    simp only [@eq_comm Bool true, decide_eq_true_eq] at *
    have hn : uint.Z r = (r.toNat : Int) := rfl
    first
    | rw [← unicode.utf8.encodeNat_2 r (by word) (by word)]; iapply HΦ; iframe; done
    | rw [← unicode.utf8.encodeNat_3 r (by word) (by word) (by word)]; iapply HΦ; iframe; done
    | rw [← unicode.utf8.encodeNat_4 r (by word) (by word)]; iapply HΦ; iframe; done
    | rw [← unicode.utf8.encodeNat_bad r.toNat (by word)]; iapply HΦ; iframe; done)

end proof

end Perennial
