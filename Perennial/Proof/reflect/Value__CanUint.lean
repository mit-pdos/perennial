/-
The proof of `reflect.Value.CanUint`.
-/
module

public import Perennial.Spec.reflect.Value__CanUint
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

theorem reflect.Value.CanUint.wp_proof
    (wp_flag_kind : reflect.flag.kind.spec (GF := GF) (hG := hG)) :
    reflect.Value.CanUint.spec (GF := GF) (hG := hG) := fun v => by
  haveI : go.NotInterface go.uintptr := ⟨by simp [go.uintptr]⟩
  wp_start as #Hinit
  wp_auto
  wp_method_call; wp_call
  wp_method_call; wp_call
  wp_auto
  wp_apply wp_flag_kind
  by_cases h12 : v.flag' &&& W64 31 = W64 12
  · rw [decide_eq_true (by rw [h12]; simp), h12]; wp_auto; iapply HΦ; itrivial
  rw [decide_eq_false h12]; wp_auto
  by_cases h11 : v.flag' &&& W64 31 = W64 11
  · rw [decide_eq_true (by rw [h11]; simp), h11]; wp_auto; iapply HΦ; itrivial
  rw [decide_eq_false h11]; wp_auto
  by_cases h10 : v.flag' &&& W64 31 = W64 10
  · rw [decide_eq_true (by rw [h10]; simp), h10]; wp_auto; iapply HΦ; itrivial
  rw [decide_eq_false h10]; wp_auto
  by_cases h9 : v.flag' &&& W64 31 = W64 9
  · rw [decide_eq_true (by rw [h9]; simp), h9]; wp_auto; iapply HΦ; itrivial
  rw [decide_eq_false h9]; wp_auto
  by_cases h8 : v.flag' &&& W64 31 = W64 8
  · rw [decide_eq_true (by rw [h8]; simp), h8]; wp_auto; iapply HΦ; itrivial
  rw [decide_eq_false h8]; wp_auto
  by_cases h7 : v.flag' &&& W64 31 = W64 7
  · rw [decide_eq_true (by rw [h7]; simp), h7]; wp_auto; iapply HΦ; itrivial
  · rw [decide_eq_false (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨h7, h8, h9, h10, h11, h12⟩)]
    rw [decide_eq_false h7]; wp_auto; iapply HΦ; itrivial

end proof

end Perennial
