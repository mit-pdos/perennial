/-
The proof of `cmp.Compare` (at `string` and the integer types).
-/
module

public import Perennial.Spec.cmp.Compare

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

-- (`isNaN` is stepped into: its spec covers fewer types)
set_option hygiene false in
local macro "compare_int" : tactic => `(tactic| (
  intro x y
  wp_start
  wp_auto
  wp_func_call; wp_call
  wp_auto
  wp_func_call; wp_call
  wp_auto
  wp_if_destruct
  · iapply HΦ
    ipureintro
    exact Or.inl ⟨by decide, Hif⟩
  wp_if_destruct
  · iapply HΦ
    ipureintro
    exact Or.inr (Or.inr ⟨by decide, Hif⟩)
  iapply HΦ
  ipureintro
  exact Or.inr (Or.inl ⟨by decide, by word⟩)))

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : cmp.Assumptions]

theorem cmp.Compare.wp_proof : cmp.Compare.spec (GF := GF) (hG := hG) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    wp_start
    wp_auto
    wp_func_call; wp_call
    wp_auto
    wp_func_call; wp_call
    wp_auto
    wp_if_destruct
    · iapply HΦ
      ipureintro
      exact Or.inl ⟨by decide, Hif⟩
    rename_i h1
    wp_if_destruct
    · iapply HΦ
      ipureintro
      exact Or.inr (Or.inr ⟨by decide, Hif⟩)
    iapply HΦ
    ipureintro
    exact Or.inr (Or.inl ⟨by decide, go.goStringLt_eq_of_not_lt (by assumption) (by assumption)⟩)
  · compare_int
  · compare_int
  · compare_int
  · compare_int
  · compare_int
  · compare_int
  · compare_int
  · compare_int
  · compare_int
  · compare_int
  · compare_int

end proof

end Perennial
