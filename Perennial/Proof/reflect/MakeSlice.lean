/-
The proof of `reflect.MakeSlice`.
-/
module

public import Perennial.Spec.reflect.MakeSlice
public import Perennial.Spec.reflect.rtype__Kind
public import Perennial.Spec.reflect.typeTok
public import Perennial.Spec.internal.reflectcore.TypeElem
public import Perennial.Spec.internal.reflectcore.MakeSliceAt
public import Perennial.Spec.internal.reflectcore.ConvertAt
public import Perennial.Spec.internal.reflectcore.Box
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

theorem reflect.MakeSlice.wp_proof
    (wp_rtype_Kind : reflect.rtype.Kind.spec (GF := GF) (hG := hG))
    (wp_typeTok : reflect.typeTok.spec (GF := GF) (hG := hG))
    (wp_TypeElem : internal.reflectcore.TypeElem.spec (GF := GF) (hG := hG))
    (wp_MakeSliceAt : internal.reflectcore.MakeSliceAt.spec (GF := GF) (hG := hG))
    (wp_ConvertAt : internal.reflectcore.ConvertAt.spec (GF := GF) (hG := hG))
    (wp_Box : internal.reflectcore.Box.spec (GF := GF) (hG := hG)) :
    reflect.MakeSlice.spec (GF := GF) (hG := hG) := by
  intro V _ _ S E _ _ _ n c hn hc
  have hU : _root_.Perennial.underlying S = go.SliceType E := go.is_underlying
  have hk : go.kindOf (go.SliceType E) = some 23 := rfl
  wp_start as #Hinit
  try wp_auto
  unfold go.tok
  have he : go.typeQuery .elem S 0 = some #(go.tok E) := by
    simp [go.typeQuery, go.is_underlying, go.NotLayoutModelled.not_layout_modelled]
  have hxE : go.convertExposed (go.SliceType E) = false := by
    have h : _root_.Perennial.underlying (go.SliceType E) = go.SliceType E := go.is_underlying
    simp only [go.convertExposed, h,
      (inferInstance : go.NotLayoutModelled (go.SliceType E)).not_layout_modelled]
  have hxS : go.convertExposed S = false := by
    simp only [go.convertExposed, hU,
      (inferInstance : go.NotLayoutModelled S).not_layout_modelled]
  wp_apply wp_rtype_Kind (T := S) 23 null hk
  try wp_auto
  have h1 : ¬ (sint.Z n < sint.Z (W64 0)) := by word
  have h2 : ¬ (sint.Z c < sint.Z (W64 0)) := by word
  have h3 : ¬ (sint.Z c < sint.Z n) := by word
  simp only [h1, decide_false]
  try wp_auto
  try simp only [h2, decide_false]
  try wp_auto
  try simp only [h3, decide_false]
  try wp_auto
  rw [show (interface.mkOk (go.PointerType S) #null : GoInterface) = go.tok S from rfl]
  wp_apply wp_typeTok S
  try wp_auto
  unfold go.tok at he ⊢
  wp_apply wp_TypeElem S null _ he
  wp_apply wp_MakeSliceAt (V := V) (T := E) _ n c hn hc as %sl ⟨Hsl, Hcap, %hcap⟩
  try wp_auto
  wp_apply wp_ConvertAt.1 (t := go.SliceType E) (u := S) sl sl null rfl rfl hxE hxS
  try wp_auto
  wp_apply wp_Box (V := GoSlice) (T := S) sl rfl as %q Hq
  try wp_auto
  rw [show (W64 128 ||| W64 23 : w64) = W64 23 ||| W64 128 by decide]
  iapply HΦ
  iframe
  ipureintro
  exact hcap

end proof

end Perennial
