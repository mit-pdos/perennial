/-
The proof of `reflect.Value.UnsafePointer`.
-/
module

public import Perennial.Spec.reflect.Value__UnsafePointer
public import Perennial.Spec.reflect.flag__kind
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

theorem reflect.Value.UnsafePointer.wp_proof
    (wp_flag_kind : reflect.flag.kind.spec (GF := GF) (hG := hG))
    (wp_ConvertAt : internal.reflectcore.ConvertAt.spec (GF := GF) (hG := hG)) :
    reflect.Value.UnsafePointer.spec (GF := GF) (hG := hG) := by
  intro E _ v l htyp hptr hk hi
  wp_start
  try wp_auto
  wp_meth1
  wp_meth1
  wp_apply wp_flag_kind
  try wp_auto
  rw [hk]
  try wp_auto
  try simp only [hi]
  try wp_auto
  rw [hptr]
  have heT : go.convertExposed (go.PointerType E) = false := by
    simp [go.convertExposed, go.is_underlying, go.NotLayoutModelled.not_layout_modelled]
  have heU : go.convertExposed «unsafe».Pointer = false := by
    have hU : _root_.Perennial.underlying «unsafe».Pointer = «unsafe».Pointer := go.is_underlying
    simp only [go.convertExposed, hU]
    rfl
  wp_apply wp_ConvertAt.1 (t := go.PointerType E) (u := «unsafe».Pointer) l l null rfl rfl heT heU
  try wp_auto
  try iapply HΦ
  first | done | (ipureintro; trivial)

end proof

end Perennial
