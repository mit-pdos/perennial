/-
The proof of `reflect.rtype.Field`.
-/
module

public import Perennial.Spec.reflect.rtype__Field
public import Perennial.Spec.reflect.rtype__Kind
public import Perennial.Spec.reflect.toType
public import Perennial.Spec.reflect.isExportedField
public import Perennial.Spec.internal.reflectcore.TypeNumField
public import Perennial.Spec.internal.reflectcore.TypeFieldType
public import Perennial.Spec.internal.reflectcore.TypeFieldName
public import Perennial.Spec.internal.reflectcore.TypeFieldEmbedded
public import Perennial.Spec.internal.gomodel.ChooseString
public import Perennial.Spec.internal.gomodel.ChooseUint64
public import Perennial.Spec.internal.gomodel.StartRead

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

/-- The first heap cell of an `int`'s points-to (its first byte). -/
theorem reflect.w64_typedPointsto_heap (l : Loc) (x : w64) (dq : DFrac) :
    typedPointsto (GF := GF) l x dq ⊢ ∃ b : w8, heapPointsto l dq #b := by
  rw [typedPointsto_unseal_eq, typedPointstoDef_w64, natBytes, bytesPointsto]
  iintro ⟨⟨H, -⟩, -⟩
  iexists (BitVec.ofNat 8 x.toNat)
  rw [go.intoVal_unfold w8]
  iexact H

theorem reflect.rtype.Field.wp_proof
    (wp_Kind : reflect.rtype.Kind.spec (GF := GF) (hG := hG))
    (wp_TypeNumField : internal.reflectcore.TypeNumField.spec (GF := GF) (hG := hG))
    (wp_TypeFieldType : internal.reflectcore.TypeFieldType.spec (GF := GF) (hG := hG))
    (wp_toType : reflect.toType.spec (GF := GF) (hG := hG))
    (wp_TypeFieldName : internal.reflectcore.TypeFieldName.spec (GF := GF) (hG := hG))
    (wp_TypeFieldEmbedded : internal.reflectcore.TypeFieldEmbedded.spec (GF := GF) (hG := hG))
    (wp_isExportedField : reflect.isExportedField.spec (GF := GF) (hG := hG))
    (wp_ChooseString : internal.gomodel.ChooseString.spec (GF := GF) (hG := hG))
    (wp_ChooseUint64 : internal.gomodel.ChooseUint64.spec (GF := GF) (hG := hG))
    (wp_StartRead : internal.gomodel.StartRead.spec (GF := GF) (hG := hG)) :
    reflect.rtype.Field.spec (GF := GF) (hG := hG) := by
  intro S fs _ _ fd ex l i hfs hi hfd hex
  have hu : _root_.Perennial.underlying S = go.StructType fs := go.is_underlying
  have hm : go.layoutModelled S = false := go.NotLayoutModelled.not_layout_modelled
  have hil : sint.nat i < fs.length := lookup_lt_Some hfd
  have hat : go.listAt fs (sint.Z i) = some fd := by
    simp only [go.listAt, hi, ↓reduceIte]; exact hfd
  have hn : go.typeQuery .numField S 0 = some #(W64 fs.length) := by simp [go.typeQuery, hu, hm]
  have ht : go.typeQuery .fieldType S (sint.Z i) = some #(go.tok (go.fieldDeclType fd)) := by
    simp [go.typeQuery, hu, hm, hat]
  have hname : go.typeQuery .fieldName S (sint.Z i) = some #(go.fieldNameOf fd) := by
    simp [go.typeQuery, hu, hm, hat]
  have hemb : go.typeQuery .fieldEmbedded S (sint.Z i) = some #(go.isEmbeddedField fd) := by
    simp [go.typeQuery, hu, hm, hat]
  wp_start as #Hinit
  wp_auto
  wp_apply wp_Kind (T := S) (u := go.StructType fs) 25 l rfl
  have h0 : ¬ sint.Z i < sint.Z (W64 0) := by word
  simp only [h0, decide_false]
  wp_auto
  wp_apply wp_TypeNumField S l _ hn
  have h1 : ¬ sint.Z (W64 fs.length) ≤ sint.Z i := by word
  simp only [h1, decide_false]
  wp_auto
  wp_apply wp_TypeFieldType S l i _ ht
  wp_apply wp_toType
  simp only [go.tok, reduceCtorEq, ↓reduceIte]
  wp_apply wp_TypeFieldName S l i _ hname
  wp_apply wp_TypeFieldEmbedded S l i _ hemb
  wp_apply wp_isExportedField _ ex hex
  -- the package path: empty for an exported field, else arbitrary
  cases ex
  · wp_auto
    wp_apply wp_ChooseString as %pp -
    wp_apply wp_ChooseString as %tag -
    wp_apply wp_ChooseUint64 as %off -
    wp_apply wp_slice_literal (V := w64) (t := go.int) _
    isplitr
    · ipureintro; rfl
    iintro %sl ⟨Hsl, -⟩
    wp_auto
    ipersist Hsl
    icases ownSlice_elem_acc (sint.Z (W64 0)) i _ DFrac.discard [i] (by decide) rfl $$ Hsl with ⟨He, -⟩
    ihave ⟨%b, He⟩ := reflect.w64_typedPointsto_heap _ _ _ $$ He
    wp_apply wp_StartRead $$ He
    iapply HΦ
    iframe Hsl
    ipureintro
    exact ⟨rfl, rfl, rfl, by simp⟩
  · wp_auto
    wp_apply wp_ChooseString as %tag -
    wp_apply wp_ChooseUint64 as %off -
    wp_apply wp_slice_literal (V := w64) (t := go.int) _
    isplitr
    · ipureintro; rfl
    iintro %sl ⟨Hsl, -⟩
    wp_auto
    ipersist Hsl
    icases ownSlice_elem_acc (sint.Z (W64 0)) i _ DFrac.discard [i] (by decide) rfl $$ Hsl with ⟨He, -⟩
    ihave ⟨%b, He⟩ := reflect.w64_typedPointsto_heap _ _ _ $$ He
    wp_apply wp_StartRead $$ He
    iapply HΦ
    iframe Hsl
    ipureintro
    exact ⟨rfl, rfl, rfl, by simp⟩

end proof

end Perennial
