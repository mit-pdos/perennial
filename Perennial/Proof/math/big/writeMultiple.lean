/-
The proof of `math/big.writeMultiple`.
-/
module

public import Perennial.Spec.math.big.writeMultiple

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : math.big.Assumptions]

theorem math.big.writeMultiple.wp_proof :
    math.big.writeMultiple.spec (GF := GF) (hG := hG) := fun r S write out text count => by
  wp_start as HS
  wp_auto
  wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %len
  wp_if_destruct
  · wp_apply wp_string_to_bytes as %b ⟨Hb,-⟩
    ihave HI : (∃ (i : w64) (buf : GoString), "count" ∷ count_ptr ↦ i ∗ "HS" ∷ S buf ∗
      "%eq" ∷ ⌜buf ++ (List.replicate (sint.nat i) text).flatten =
        out ++ (List.replicate (sint.nat count) text).flatten⌝ : IProp GF) $$ [count HS]
    · iexists count,out; iframe; ipureintro; rfl
    wp_for HI
    by_cases more : sint.Z (W64 0) < sint.Z i
    · rw [decide_eq_true more,ite_eq_left rfl]
      wp_auto
      wp_apply write buf b text $$ [$HS $Hb] as %n %err ⟨HS,Hb⟩
      wp_for_post
      iframe
      iexists i-W64 1,buf ++ text
      iframe; ipureintro
      rw [← eq,show sint.nat i = sint.nat (i-W64 1)+1 by word,List.replicate_succ,
        List.flatten_cons,List.append_assoc]
    rw [decide_eq_false more,ite_eq_right (by decide),ite_eq_right (by decide)]
    wp_auto
    simp only [show sint.nat i = 0 by word,List.replicate_zero,List.flatten_nil,List.append_nil] at eq
    iapply HΦ; rw [← eq]; iframe
  have e : text = [] := List.eq_nil_of_length_eq_zero (by word)
  subst text
  iapply HΦ; simp; iframe

end proof

end Perennial
