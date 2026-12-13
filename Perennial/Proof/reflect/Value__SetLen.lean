/-
The proof of `reflect.Value.SetLen`.
-/
module

public import Perennial.Spec.reflect.Value__SetLen
public import Perennial.Spec.internal.reflectcore.TypeElem
public import Perennial.Spec.internal.reflectcore.TypeUnderlying
public import Perennial.Spec.internal.reflectcore.PtrTok
public import Perennial.Spec.internal.reflectcore.ConvertAt
public import Perennial.Spec.internal.reflectcore.SliceCap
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

theorem reflect.Value.SetLen.wp_proof
    (wp_TypeElem : internal.reflectcore.TypeElem.spec (GF := GF) (hG := hG))
    (wp_TypeUnderlying : internal.reflectcore.TypeUnderlying.spec (GF := GF) (hG := hG))
    (wp_PtrTok : internal.reflectcore.PtrTok.spec (GF := GF) (hG := hG))
    (wp_ConvertAt : internal.reflectcore.ConvertAt.spec (GF := GF) (hG := hG))
    (wp_SliceCap : internal.reflectcore.SliceCap.spec (GF := GF) (hG := hG))
    (wp_SliceSetLen : internal.reflectcore.SliceSetLen.spec (GF := GF) (hG := hG)) :
    reflect.Value.SetLen.spec (GF := GF) (hG := hG) := by
  haveI : go.NotInterface go.uintptr := ⟨by simp [go.uintptr]⟩
  intro V _ _ S E _ _ _ v q s n htyp hptr hf hn hc
  have hU : _root_.Perennial.underlying S = go.SliceType E := go.is_underlying
  have hb : v.flag' &&& W64 96 = W64 0 ∧ v.flag' &&& W64 256 ≠ W64 0 ∧
      v.flag' &&& W64 31 = W64 23 := by
    have h : (W64 23 ||| W64 128 ||| W64 256 : w64) &&& W64 96 = W64 0 ∧
        (W64 23 ||| W64 128 ||| W64 256 : w64) &&& W64 256 ≠ W64 0 ∧
        (W64 23 ||| W64 128 ||| W64 256 : w64) &&& W64 31 = W64 23 := by decide
    rw [hf]; exact h
  wp_start as Hq
  try wp_auto
  iterate 6 ((try wp_meth1); (try dsimp only); (try simp only [hb.1, hb.2.1, hb.2.2, decide_true, decide_false, Bool.not_true, Bool.not_false, ne_eq, not_false_eq_true]); (try wp_auto))
  wp_method_call; wp_call
  unfold Slice'
  try wp_auto
  try simp only [hb.2.2]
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
  wp_apply wp_SliceCap E #null q (DFrac.own 1) s $$ [$Hq] as Hq
  try wp_auto
  have hgt : ¬ (uint.Z s.cap < uint.Z n) := by
    have : sint.Z s.cap ≥ 0 := by omega
    word
  simp only [hgt, decide_false]
  try wp_auto
  wp_apply wp_SliceSetLen (V := V) #null q s n hn hc $$ [$Hq] as Hq
  try wp_auto
  iapply HΦ
  iexact Hq

end proof

end Perennial
