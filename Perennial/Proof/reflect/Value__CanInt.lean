/-
The proof of `reflect.Value.CanInt`.
-/
module

public import Perennial.Spec.reflect.Value__CanInt
public import Perennial.Spec.reflect.flag__kind

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : reflect.Assumptions]

theorem reflect.Value.CanInt.wp_proof
    (wp_flag_kind : reflect.flag.kind.spec (GF := GF) (hG := hG)) :
    reflect.Value.CanInt.spec (GF := GF) (hG := hG) := fun v => by
  haveI : go.NotInterface go.uintptr := ⟨by simp [go.uintptr]⟩
  wp_start as #Hinit
  wp_auto
  wp_method_call; wp_call
  wp_method_call; wp_call
  wp_auto
  wp_apply wp_flag_kind
  by_cases h6 : v.flag' &&& W64 31 = W64 6
  · rw [decide_eq_true (by rw [h6]; simp), h6]; wp_auto; iapply HΦ; itrivial
  rw [decide_eq_false h6]; wp_auto
  by_cases h5 : v.flag' &&& W64 31 = W64 5
  · rw [decide_eq_true (by rw [h5]; simp), h5]; wp_auto; iapply HΦ; itrivial
  rw [decide_eq_false h5]; wp_auto
  by_cases h4 : v.flag' &&& W64 31 = W64 4
  · rw [decide_eq_true (by rw [h4]; simp), h4]; wp_auto; iapply HΦ; itrivial
  rw [decide_eq_false h4]; wp_auto
  by_cases h3 : v.flag' &&& W64 31 = W64 3
  · rw [decide_eq_true (by rw [h3]; simp), h3]; wp_auto; iapply HΦ; itrivial
  rw [decide_eq_false h3]; wp_auto
  by_cases h2 : v.flag' &&& W64 31 = W64 2
  · rw [decide_eq_true (by rw [h2]; simp), h2]; wp_auto; iapply HΦ; itrivial
  · rw [decide_eq_false (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨h2, h3, h4, h5, h6⟩)]
    rw [decide_eq_false h2]; wp_auto; iapply HΦ; itrivial

end proof

end Perennial
