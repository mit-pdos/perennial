/-
The proof of `reflect.Value.Len`.
-/
module

public import Perennial.Spec.reflect.Value__Len
public import Perennial.Spec.reflect.flag__kind
public import Perennial.Spec.reflect.Value__mapData
public import Perennial.Spec.internal.reflectcore.TypeElem
public import Perennial.Spec.internal.reflectcore.TypeKey
public import Perennial.Spec.internal.reflectcore.MapLen
public import Perennial.Spec.internal.reflectcore.TypeUnderlying
public import Perennial.Spec.internal.reflectcore.PtrTok
public import Perennial.Spec.internal.reflectcore.ConvertAt
public import Perennial.Spec.internal.reflectcore.SliceLen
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

theorem reflect.Value.Len.wp_proof
    (wp_flag_kind : reflect.flag.kind.spec (GF := GF) (hG := hG))
    (wp_TypeElem : internal.reflectcore.TypeElem.spec (GF := GF) (hG := hG))
    (wp_TypeUnderlying : internal.reflectcore.TypeUnderlying.spec (GF := GF) (hG := hG))
    (wp_PtrTok : internal.reflectcore.PtrTok.spec (GF := GF) (hG := hG))
    (wp_ConvertAt : internal.reflectcore.ConvertAt.spec (GF := GF) (hG := hG))
    (wp_SliceLen : internal.reflectcore.SliceLen.spec (GF := GF) (hG := hG))
    (wp_TypeKey : internal.reflectcore.TypeKey.spec (GF := GF) (hG := hG))
    (wp_mapData : reflect.Value.mapData.spec (GF := GF) (hG := hG))
    (wp_MapLen : internal.reflectcore.MapLen.spec (GF := GF) (hG := hG)) :
    reflect.Value.Len.spec (GF := GF) (hG := hG) := by
  haveI : go.NotInterface go.uintptr := ⟨by simp [go.uintptr]⟩
  constructor
  · intro S E _ _ v q dq s htyp hptr hk
    have hU : _root_.Perennial.underlying S = go.SliceType E := go.is_underlying
    wp_start as Hq
    try wp_auto
    wp_apply wp_flag_kind
    simp only [hk]
    wp_auto
    wp_meth1
    rw [htyp]
    have he : go.typeQuery .elem S 0 = some #(go.tok E) := by
      simp [go.typeQuery, go.is_underlying, go.NotLayoutModelled.not_layout_modelled]
    unfold go.tok at he ⊢
    wp_apply wp_TypeElem S null _ he
    wp_meth1
    wp_meth1
    rw [htyp]
    unfold go.tok
    wp_apply wp_TypeUnderlying S null
    rw [hU]
    unfold go.tok
    wp_apply wp_PtrTok
    rw [hptr]
    unfold go.tok
    wp_apply wp_ConvertAt.1 (t := go.PointerType S) (u := go.PointerType (go.SliceType E)) q q null
      rfl rfl (go.convertExposed_pointer S) (go.convertExposed_pointer (go.SliceType E))
    wp_apply wp_SliceLen E #null q dq s $$ [$Hq] as Hq
    try wp_auto
    iapply HΦ
    iexact Hq
  · intro K V _ _ _ _ _ M Kt Vt _ _ v m dq dqm E
    have hU : _root_.Perennial.underlying M = go.MapType Kt Vt := go.is_underlying
    have hm : go.layoutModelled M = false := go.NotLayoutModelled.not_layout_modelled
    have hq1 : go.typeQuery .key M 0 = some #(go.tok Kt) := by simp [go.typeQuery, hU, hm]
    have hq2 : go.typeQuery .elem M 0 = some #(go.tok Vt) := by simp [go.typeQuery, hU, hm]
    wp_start as ⟨Hv, Hm⟩
    ihave %hv := Value.holds_kind (u := go.MapType Kt Vt) (k := 21) rfl $$ Hv
    obtain ⟨htyp, hk, -⟩ := hv
    unfold go.tok at htyp hq1 hq2
    wp_auto
    wp_apply wp_flag_kind
    simp only [hk]
    wp_auto
    wp_meth1
    wp_apply wp_flag_kind
    simp only [hk]
    wp_auto
    wp_meth1
    rw [htyp]
    wp_apply wp_TypeKey M null _ hq1
    wp_apply wp_TypeElem M null _ hq2
    wp_apply wp_mapData v m dq $$ [$Hv] as Hv
    wp_apply wp_MapLen Kt Vt #null #null m dqm E $$ [$Hm] as ⟨Hm, %hs⟩
    iapply HΦ
    iframe Hv Hm
    ipureintro; exact hs

end proof

end Perennial
