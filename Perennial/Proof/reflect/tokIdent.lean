/-
The proof of `reflect.tokIdent`.
-/
module

public import Perennial.Spec.reflect.tokIdent
public import Perennial.Spec.internal.reflectcore.TypeIdentByName
public import Perennial.Spec.internal.reflectcore.TypeKind
public import Perennial.Spec.internal.reflectcore.TypeUnderlying
public import Perennial.Spec.internal.reflectcore.TypeElem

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

theorem reflect.tokIdent.wp_proof
    (wp_TypeIdentByName : internal.reflectcore.TypeIdentByName.spec (GF := GF) (hG := hG))
    (wp_TypeKind : internal.reflectcore.TypeKind.spec (GF := GF) (hG := hG))
    (wp_TypeUnderlying : internal.reflectcore.TypeUnderlying.spec (GF := GF) (hG := hG))
    (wp_TypeElem : internal.reflectcore.TypeElem.spec (GF := GF) (hG := hG)) :
    reflect.tokIdent.spec (GF := GF) (hG := hG) := by
  -- the case `go.identByName T`, also the recursive call's on a slice's element type
  have hbase : ∀ T : go.GoType, go.identByName T = true →
      {{ isPkgInit (PROP := IProp GF) pkg_id.reflect }}
        (App (Val (@! tokIdent)) (Val #(go.tok T)))
      {{ RET #true; True }} := by
    intro T hid
    wp_start as #Hinit
    try wp_auto
    unfold go.tok
    wp_apply wp_TypeIdentByName T null
    rw [hid]
    try wp_auto
    iapply HΦ
    itrivial
  intro T hT
  rcases hT with hid | ⟨E, rfl, hE⟩
  · exact hbase T hid
  wp_start as #Hinit
  try wp_auto
  unfold go.tok
  wp_apply wp_TypeIdentByName (go.SliceType E) null
  rw [show go.identByName (go.SliceType E) = false from rfl]
  try wp_auto
  have hU : _root_.Perennial.underlying (go.SliceType E) = go.SliceType E := go.is_underlying
  wp_apply wp_TypeKind (T := go.SliceType E) (u := go.SliceType E) 23 null rfl
  try wp_auto
  wp_apply wp_TypeUnderlying (go.SliceType E) null
  rw [hU]
  try wp_auto
  have he : go.typeQuery .elem (go.SliceType E) 0 = some #(go.tok E) := by
    simp [go.typeQuery, hU, go.NotLayoutModelled.not_layout_modelled]
  unfold go.tok at he
  wp_apply wp_TypeElem (go.SliceType E) null _ he
  try wp_auto
  rw [show (interface.mkOk (go.PointerType E) #null : GoInterface) = go.tok E from rfl]
  wp_apply hbase E hE
  try wp_auto
  iapply HΦ
  itrivial

end proof

end Perennial
