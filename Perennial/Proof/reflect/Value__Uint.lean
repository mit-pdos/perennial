/-
The proof of `reflect.Value.Uint`.
-/
module

public import Perennial.Spec.reflect.Value__Uint
public import Perennial.Spec.reflect.flag__kind
public import Perennial.Spec.internal.reflectcore.Load
public import Perennial.Spec.internal.reflectcore.ConvertAt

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

theorem reflect.Value.Uint.wp_proof
    (wp_flag_kind : reflect.flag.kind.spec (GF := GF) (hG := hG))
    (wp_Load : internal.reflectcore.Load.spec (GF := GF) (hG := hG))
    (wp_ConvertAt : internal.reflectcore.ConvertAt.spec (GF := GF) (hG := hG)) :
    reflect.Value.Uint.spec (GF := GF) (hG := hG) :=
    fun {V} _ _ {T u} _ _ v {_k} q dq x y _ hni hnn heT ⟨hptr, hfk⟩ hk => by
  haveI : go.NotInterface go.uintptr := ⟨by simp [go.uintptr]⟩
  wp_start as Hq
  wp_auto
  wp_method_call; wp_call
  wp_method_call; wp_call
  wp_auto
  wp_apply wp_flag_kind
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with hk | hk | hk | hk | hk | hk <;>
  · rw [hfk, hk]
    wp_auto
    rw [hptr]
    wp_apply (wp_Load.1 (V := V) (T := T) (Tu := u) q dq x hni hnn) $$ [$Hq] as Hq
    have heU : go.convertExposed go.uint64 = false := by
      have hU : _root_.Perennial.underlying go.uint64 = go.uint64 := go.is_underlying
      simp only [go.convertExposed, hU]
      rfl
    wp_apply (wp_ConvertAt.1 (t := T) (u := go.uint64) (uu := go.uint64) x y null rfl rfl heT heU)
    iapply HΦ
    iexact Hq

end proof

end Perennial
