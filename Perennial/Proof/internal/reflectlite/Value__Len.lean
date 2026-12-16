/-
The proof of `internal.reflectlite.Value.Len`.
-/
module

public import Perennial.Spec.internal.reflectlite.Value__Len
public import Perennial.Spec.internal.reflectlite.flag__kind
public import Perennial.Spec.internal.reflectcore.TypeElem
public import Perennial.Spec.internal.reflectcore.TypeUnderlying
public import Perennial.Spec.internal.reflectcore.PtrTok
public import Perennial.Spec.internal.reflectcore.ConvertAt
public import Perennial.Spec.internal.reflectcore.SliceLen

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : internal.reflectlite.Assumptions]

theorem internal.reflectlite.Value.Len.wp_proof
    (wp_flag_kind : internal.reflectlite.flag.kind.spec (GF := GF) (hG := hG))
    (wp_TypeElem : internal.reflectcore.TypeElem.spec (GF := GF) (hG := hG))
    (wp_TypeUnderlying : internal.reflectcore.TypeUnderlying.spec (GF := GF) (hG := hG))
    (wp_PtrTok : internal.reflectcore.PtrTok.spec (GF := GF) (hG := hG))
    (wp_ConvertAt : internal.reflectcore.ConvertAt.spec (GF := GF) (hG := hG))
    (wp_SliceLen : internal.reflectcore.SliceLen.spec (GF := GF) (hG := hG)) :
    internal.reflectlite.Value.Len.spec (GF := GF) (hG := hG) := by
  haveI : go.NotInterface go.uintptr := ⟨by simp [go.uintptr]⟩
  intro S E _ _ v q dq s htyp hptr hk
  have hU : _root_.Perennial.underlying S = go.SliceType E := go.is_underlying
  wp_start as Hq
  try wp_auto
  wp_meth1
  wp_meth1
  wp_apply wp_flag_kind
  try wp_auto
  rw [hk]
  have h23 : W8 (uint.Z (W64 23)) = W8 23 := rfl
  rw [h23]
  try wp_auto
  wp_meths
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
  try wp_auto
  wp_meths
  rw [htyp]
  have he : go.typeQuery .elem S 0 = some #(go.tok E) := by
    simp [go.typeQuery, go.is_underlying, go.NotLayoutModelled.not_layout_modelled]
  unfold go.tok at he ⊢
  wp_apply wp_TypeElem S null _ he
  try wp_auto
  wp_apply wp_SliceLen E #null q dq s $$ [$Hq] as Hq
  try wp_auto
  iapply HΦ
  iexact Hq

end proof

end Perennial
