/-
The proof of `reflect.Value.grow`.
-/
module

public import Perennial.Spec.reflect.Value__grow_
public import Perennial.Spec.internal.reflectcore.TypeElem
public import Perennial.Spec.internal.reflectcore.TypeUnderlying
public import Perennial.Spec.internal.reflectcore.PtrTok
public import Perennial.Spec.internal.reflectcore.ConvertAt
public import Perennial.Spec.internal.reflectcore.SliceLen
public import Perennial.Spec.internal.reflectcore.SliceCap
public import Perennial.Spec.internal.reflectcore.SliceGrow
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

theorem reflect.Value.grow.wp_proof
    (wp_TypeElem : internal.reflectcore.TypeElem.spec (GF := GF) (hG := hG))
    (wp_TypeUnderlying : internal.reflectcore.TypeUnderlying.spec (GF := GF) (hG := hG))
    (wp_PtrTok : internal.reflectcore.PtrTok.spec (GF := GF) (hG := hG))
    (wp_ConvertAt : internal.reflectcore.ConvertAt.spec (GF := GF) (hG := hG))
    (wp_SliceLen : internal.reflectcore.SliceLen.spec (GF := GF) (hG := hG))
    (wp_SliceCap : internal.reflectcore.SliceCap.spec (GF := GF) (hG := hG))
    (wp_SliceGrow : internal.reflectcore.SliceGrow.spec (GF := GF) (hG := hG)) :
    reflect.Value.grow.spec (GF := GF) (hG := hG) := by
  haveI : go.NotInterface go.uintptr := ⟨by simp [go.uintptr]⟩
  intro V _ _ S E _ _ _ v q s xs n htyp hptr hn hov
  have hU : _root_.Perennial.underlying S = go.SliceType E := go.is_underlying
  wp_start as ⟨Hq, Hs, Hcap⟩
  ihave %Hwf := ownSlice_wf $$ Hs
  try wp_auto
  wp_meth1
  try wp_meth1
  rw [htyp]
  have he : go.typeQuery .elem S 0 = some #(go.tok E) := by
    simp [go.typeQuery, go.is_underlying, go.NotLayoutModelled.not_layout_modelled]
  unfold go.tok at he ⊢
  wp_apply wp_TypeElem S null _ he
  wp_meth1
  wp_meth1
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
  try wp_auto
  have hn0 : ¬ (sint.Z n < sint.Z (W64 0)) := by word
  simp only [hn0, decide_false, Bool.true_eq_false]
  try wp_auto
  wp_apply wp_SliceLen E #null q (DFrac.own 1) s $$ [$Hq] as Hq
  try wp_auto
  have hof : ¬ (sint.Z (s.len + n) < sint.Z (W64 0)) := by word
  simp only [hof, decide_false, Bool.true_eq_false]
  try wp_auto
  wp_apply wp_SliceLen E #null q (DFrac.own 1) s $$ [$Hq] as Hq
  try wp_auto
  wp_apply wp_SliceCap E #null q (DFrac.own 1) s $$ [$Hq] as Hq
  try wp_auto
  by_cases hgt : sint.Z s.cap < sint.Z (s.len + n)
  · simp only [hgt, decide_true]
    try wp_auto
    wp_apply wp_SliceGrow (V := V) #null q s xs n hn (by word) hov $$ [$Hq $Hs $Hcap] as
      %s' ⟨Hq, Hs, Hcap, %hs'⟩
    try wp_auto
    iapply HΦ
    iframe
    ipureintro
    exact hs'
  · simp only [hgt, decide_false, Bool.true_eq_false]
    try wp_auto
    ihave Hcap := ownSliceCap_ownSliceCapZeroFrom _ $$ Hcap
    iapply HΦ
    iframe
    ipureintro
    refine ⟨rfl, ?_⟩
    word

end proof

end Perennial
