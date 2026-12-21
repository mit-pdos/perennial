/-
The proof of `reflect.Value.String`.
-/
module

public import Perennial.Spec.reflect.Value__String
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

theorem reflect.Value.String.wp_proof
    (wp_flag_kind : reflect.flag.kind.spec (GF := GF) (hG := hG))
    (wp_Load : internal.reflectcore.Load.spec (GF := GF) (hG := hG))
    (wp_ConvertAt : internal.reflectcore.ConvertAt.spec (GF := GF) (hG := hG)) :
    reflect.Value.String.spec (GF := GF) (hG := hG) := by
  haveI : go.NotInterface go.uintptr := ⟨by simp [go.uintptr]⟩
  haveI : go.NotInterface go.string := ⟨by simp [go.string]⟩
  constructor
  · intro T _ _ v q dq s ⟨hptr, hk⟩
    wp_start as Hq
    wp_auto
    wp_method_call; wp_call
    wp_method_call; wp_call
    wp_auto
    wp_apply wp_flag_kind
    rw [hk]
    wp_auto
    rw [hptr]
    wp_apply (wp_Load.1 (V := GoString) (T := T) (Tu := go.string) q dq s rfl rfl) $$ [$Hq] as Hq
    have heT : go.convertExposed T = false := by
      have hT : _root_.Perennial.underlying T = go.string := go.is_underlying
      simp only [go.convertExposed, hT, go.NotLayoutModelled.not_layout_modelled]
      rfl
    have heU : go.convertExposed go.string = false := by
      have hU : _root_.Perennial.underlying go.string = go.string := go.is_underlying
      simp only [go.convertExposed, hU]
      rfl
    wp_apply (wp_ConvertAt.1 (t := T) (u := go.string) (uu := go.string) s s null rfl rfl heT heU)
    iapply HΦ
    iexact Hq
  · intro v hk
    wp_start as #Hinit
    wp_auto
    wp_method_call; wp_call
    wp_method_call; wp_call
    wp_auto
    wp_apply wp_flag_kind
    rw [hk]
    wp_auto
    wp_method_call; wp_call
    wp_auto
    wp_method_call; wp_call
    wp_auto
    wp_method_call; wp_call
    wp_method_call; wp_call
    wp_auto
    wp_apply wp_flag_kind
    rw [hk]
    wp_auto
    iapply HΦ
    itrivial

end proof

end Perennial
