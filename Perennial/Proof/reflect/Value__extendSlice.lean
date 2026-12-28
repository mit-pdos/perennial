/-
The proof of `reflect.Value.extendSlice`.
-/
module

public import Perennial.Spec.reflect.Value__extendSlice
public import Perennial.Spec.reflect.Value__grow_
public import Perennial.Spec.internal.reflectcore.TypeElem
public import Perennial.Spec.internal.reflectcore.TypeUnderlying
public import Perennial.Spec.internal.reflectcore.PtrTok
public import Perennial.Spec.internal.reflectcore.ConvertAt
public import Perennial.Spec.internal.reflectcore.Load
public import Perennial.Spec.internal.reflectcore.Box
public import Perennial.Spec.internal.reflectcore.SliceLen
public import Perennial.Spec.internal.reflectcore.SliceSetLen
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

theorem reflect.Value.extendSlice.wp_proof
    (wp_grow : reflect.Value.grow.spec (GF := GF) (hG := hG))
    (wp_TypeElem : internal.reflectcore.TypeElem.spec (GF := GF) (hG := hG))
    (wp_TypeUnderlying : internal.reflectcore.TypeUnderlying.spec (GF := GF) (hG := hG))
    (wp_PtrTok : internal.reflectcore.PtrTok.spec (GF := GF) (hG := hG))
    (wp_ConvertAt : internal.reflectcore.ConvertAt.spec (GF := GF) (hG := hG))
    (wp_Load : internal.reflectcore.Load.spec (GF := GF) (hG := hG))
    (wp_Box : internal.reflectcore.Box.spec (GF := GF) (hG := hG))
    (wp_SliceLen : internal.reflectcore.SliceLen.spec (GF := GF) (hG := hG))
    (wp_SliceSetLen : internal.reflectcore.SliceSetLen.spec (GF := GF) (hG := hG)) :
    reflect.Value.extendSlice.spec (GF := GF) (hG := hG) := by
  haveI : go.NotInterface go.uintptr := ⟨by simp [go.uintptr]⟩
  intro V _ _ S E _ _ _ v q dq s xs n htyp hptr hk hro hn hov
  have hU : _root_.Perennial.underlying S = go.SliceType E := go.is_underlying
  obtain ⟨t, p, f⟩ := v
  simp only at htyp hptr hk hro
  subst htyp hptr
  have hz : ∀ f : w64, f &&& W64 31 = W64 23 → f ≠ W64 0 := by
    rintro f h rfl
    exact absurd h (by decide)
  have hnz := hz f hk
  have he : go.typeQuery .elem S 0 = some #(go.tok E) := by
    simp [go.typeQuery, go.is_underlying, go.NotLayoutModelled.not_layout_modelled]
  wp_start as ⟨Hq, Hs, Hcap⟩
  ihave %Hwf := ownSlice_wf $$ Hs
  try wp_auto
  wp_meth1
  iterate 2 ((try simp only [hro, hnz, decide_true, decide_false, Bool.not_true, Bool.not_false]); (try wp_auto))
  wp_method_call; wp_call
  unfold Slice'
  try wp_auto
  try simp only [hk]
  try wp_auto
  wp_apply wp_Load.1 (T := S) (Tu := go.SliceType E) q dq s rfl rfl $$ [$Hq] as Hq
  try wp_auto
  wp_apply wp_Box (V := GoSlice) (T := S) (Tu := go.SliceType E) s rfl as %q' Hq'
  try wp_auto
  rw [show (W64 128 ||| W64 23 : w64) = W64 23 ||| W64 128 by decide]
  wp_apply wp_grow (V := V) (S := S) (E := E) _ q' s xs n rfl rfl hn hov $$ [$Hq' $Hs $Hcap] as
    %s' ⟨Hq', Hs, Hcap, %hs'⟩
  try wp_auto
  wp_meth1
  unfold go.tok at he ⊢
  wp_apply wp_TypeElem S null _ he
  try wp_auto
  wp_meth1
  wp_meth1
  try unfold go.tok
  wp_apply wp_TypeUnderlying S null
  rw [hU]
  unfold go.tok
  wp_apply wp_PtrTok
  try unfold go.tok
  wp_apply wp_ConvertAt.1 (t := go.PointerType S) (u := go.PointerType (go.SliceType E)) q' q' null
    rfl rfl (go.convertExposed_pointer S) (go.convertExposed_pointer (go.SliceType E))
  try wp_auto
  wp_apply wp_SliceLen E #null q' (DFrac.own 1) s' $$ [$Hq'] as Hq'
  try wp_auto
  have hl : sint.Z (s'.len + n) = sint.Z s.len + sint.Z n := by rw [hs'.1]; word
  wp_apply wp_SliceSetLen (V := V) #null q' s' (s'.len + n) (by omega) (by omega) $$ [$Hq'] as Hq'
  try wp_auto
  ihave Hcap := ownSliceCapZeroFrom_ownSliceCap _ _ $$ Hcap
  ihave %Hl1 := ownSlice_len $$ Hs
  icases ownSlice_slice_into_capacity (W64 0) (s'.len + n) s' xs $$ [Hs Hcap] with ⟨%ys, -, Hs, Hcap⟩
  · iframe Hs Hcap
    ipureintro
    rw [hs'.1] at hl ⊢
    refine ⟨by decide, ?_, ?_, ?_⟩ <;> first | omega | (rw [hs'.1] at hl; omega) | word
  ihave %Hl2 := ownSlice_len $$ Hs
  rw [show sint.nat (W64 0) = 0 from rfl, List.drop_zero] at *
  iapply HΦ $$ %q' %_ %ys
  iframe
  ipureintro
  have h := Hl2.1
  simp only [slice.slice, List.length_append] at h
  have h2 := Hl1.1
  rw [hs'.1] at h h2
  word

end proof

end Perennial
