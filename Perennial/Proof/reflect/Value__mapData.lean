/-
The proof of `reflect.Value.mapData`.
-/
module

public import Perennial.Spec.reflect.Value__mapData
public import Perennial.Spec.internal.reflectcore.Load
public import Perennial.Spec.internal.reflectcore.TypeUnderlying
public import Perennial.Spec.internal.reflectcore.ConvertAt
public import Perennial.Proof.internal.reflectlite.Base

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

theorem reflect.Value.mapData.wp_proof
    (wp_Load : internal.reflectcore.Load.spec (GF := GF) (hG := hG))
    (wp_TypeUnderlying : internal.reflectcore.TypeUnderlying.spec (GF := GF) (hG := hG))
    (wp_ConvertAt : internal.reflectcore.ConvertAt.spec (GF := GF) (hG := hG)) :
    reflect.Value.mapData.spec (GF := GF) (hG := hG) := by
  haveI : go.NotInterface go.uintptr := ⟨by simp [go.uintptr]⟩
  intro M Kt Vt _ _ v m dq
  have hU : _root_.Perennial.underlying M = go.MapType Kt Vt := go.is_underlying
  have hcM : go.convertExposed M = false := by
    simp [go.convertExposed, hU, go.NotLayoutModelled.not_layout_modelled]
  have hcU : go.convertExposed (go.MapType Kt Vt) = false := by
    have : _root_.Perennial.underlying (go.MapType Kt Vt) = go.MapType Kt Vt := go.is_underlying
    simp [go.convertExposed, this, go.NotLayoutModelled.not_layout_modelled]
  wp_start as Hv
  unfold Value.holds
  icases Hv with ⟨%hv, Hv⟩
  have htyp := hv.1
  unfold go.tok at htyp
  wp_auto
  icases Hv with (%hd | ⟨%q, %hq, Hq⟩)
  · rw [decide_eq_true hd.2.1]
    wp_auto
    wp_meth1
    rw [htyp]
    wp_apply wp_TypeUnderlying M null
    rw [hU, hd.2.2]
    unfold go.tok
    wp_apply wp_ConvertAt.1 (t := M) (u := go.MapType Kt Vt) m m null rfl rfl hcM hcU
    iapply HΦ
    isplitl []
    · ipureintro; rw [hU] at hv; exact ⟨rfl, hv.2⟩
    ileft; ipureintro; exact ⟨hd.1, hd.2.1, rfl⟩
  · rw [decide_eq_false hq.1]
    wp_auto
    rw [hq.2]
    wp_apply wp_Load.1 (T := M) (Tu := go.MapType Kt Vt) q dq m rfl rfl $$ [$Hq] as Hq
    wp_meth1
    rw [htyp]
    wp_apply wp_TypeUnderlying M null
    rw [hU]
    unfold go.tok
    wp_apply wp_ConvertAt.1 (t := M) (u := go.MapType Kt Vt) m m null rfl rfl hcM hcU
    iapply HΦ
    isplitl []
    · ipureintro; rw [hU] at hv; exact ⟨rfl, hv.2⟩
    iright; iexists q; iframe Hq; ipureintro; exact ⟨hq.1, rfl⟩

end proof

end Perennial
