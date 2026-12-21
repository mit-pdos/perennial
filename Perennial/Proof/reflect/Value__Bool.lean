/-
The proof of `reflect.Value.Bool`.
-/
module

public import Perennial.Spec.reflect.Value__Bool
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

theorem reflect.Value.Bool.wp_proof
    (wp_flag_kind : reflect.flag.kind.spec (GF := GF) (hG := hG))
    (wp_Load : internal.reflectcore.Load.spec (GF := GF) (hG := hG))
    (wp_ConvertAt : internal.reflectcore.ConvertAt.spec (GF := GF) (hG := hG)) :
    reflect.Value.Bool.spec (GF := GF) (hG := hG) := fun {T} _ _ v q dq b ⟨hptr, hk⟩ => by
  haveI : go.NotInterface go.uintptr := ⟨by simp [go.uintptr]⟩
  haveI : go.NotInterface go.bool := ⟨by simp [go.bool]⟩
  wp_start as Hq
  wp_auto
  wp_method_call; wp_call
  wp_method_call; wp_call
  wp_auto
  wp_apply wp_flag_kind
  rw [hk]
  wp_auto
  rw [hptr]
  wp_apply (wp_Load.1 (V := Bool) (T := T) (Tu := go.bool) q dq b rfl rfl) $$ [$Hq] as Hq
  have heT : go.convertExposed T = false := by
    have hT : _root_.Perennial.underlying T = go.bool := go.is_underlying
    simp only [go.convertExposed, hT, go.NotLayoutModelled.not_layout_modelled]
    rfl
  have heU : go.convertExposed go.bool = false := by
    have hU : _root_.Perennial.underlying go.bool = go.bool := go.is_underlying
    simp only [go.convertExposed, hU]
    rfl
  wp_apply (wp_ConvertAt.1 (t := T) (u := go.bool) (uu := go.bool) b b null rfl rfl heT heU)
  iapply HΦ
  iexact Hq

end proof

end Perennial
