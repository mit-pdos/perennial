/-
The proof of `reflect.Value.Field`.
-/
module

public import Perennial.Spec.reflect.Value__Field
public import Perennial.Spec.reflect.flag__kind
public import Perennial.Spec.reflect.isExportedField
public import Perennial.Spec.internal.reflectcore.TypeNumField
public import Perennial.Spec.internal.reflectcore.TypeFieldType
public import Perennial.Spec.internal.reflectcore.TypeKind
public import Perennial.Spec.internal.reflectcore.TypeFieldName
public import Perennial.Spec.internal.reflectcore.TypeFieldEmbedded
public import Perennial.Spec.internal.reflectcore.FieldRefAt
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

theorem reflect.Value.Field.wp_proof
    (wp_flag_kind : reflect.flag.kind.spec (GF := GF) (hG := hG))
    (wp_isExportedField : reflect.isExportedField.spec (GF := GF) (hG := hG))
    (wp_TypeNumField : internal.reflectcore.TypeNumField.spec (GF := GF) (hG := hG))
    (wp_TypeFieldType : internal.reflectcore.TypeFieldType.spec (GF := GF) (hG := hG))
    (wp_TypeKind : internal.reflectcore.TypeKind.spec (GF := GF) (hG := hG))
    (wp_TypeFieldName : internal.reflectcore.TypeFieldName.spec (GF := GF) (hG := hG))
    (wp_TypeFieldEmbedded : internal.reflectcore.TypeFieldEmbedded.spec (GF := GF) (hG := hG))
    (wp_FieldRefAt : internal.reflectcore.FieldRefAt.spec (GF := GF) (hG := hG)) :
    reflect.Value.Field.spec (GF := GF) (hG := hG) := by
  haveI : go.NotInterface go.uintptr := ⟨by simp [go.uintptr]⟩
  intro S fs _ _ V _ _ fd _ k ex v q i htyp hptr hk h128 hq hfs hi hfd hblank hex hseen hkind
  have hu : _root_.Perennial.underlying S = go.StructType fs := go.is_underlying
  have hm : go.layoutModelled S = false := go.NotLayoutModelled.not_layout_modelled
  have hil : sint.nat i < fs.length := lookup_lt_Some hfd
  have hat : go.listAt fs (sint.Z i) = some fd := by
    simp only [go.listAt, hi, ↓reduceIte]; exact hfd
  have hn : go.typeQuery .numField S 0 = some #(W64 fs.length) := by simp [go.typeQuery, hu, hm]
  have ht : go.typeQuery .fieldType S (sint.Z i) = some #(go.tok (go.fieldDeclType fd)) := by
    simp [go.typeQuery, hu, hm, hat]
  have hname : go.typeQuery .fieldName S (sint.Z i) = some #(go.fieldDeclName fd) := by
    simp [go.typeQuery, hu, hm, hat, go.fieldNameOf, hblank]
  have hemb : go.typeQuery .fieldEmbedded S (sint.Z i) = some #(go.isEmbeddedField fd) := by
    simp [go.typeQuery, hu, hm, hat]
  haveI : go.fieldDeclType fd ↓u _root_.Perennial.underlying (go.fieldDeclType fd) := ⟨rfl⟩
  have hkl := reflect.kindOf_lt hkind
  unfold go.tok at htyp ht
  wp_start
  wp_auto
  wp_apply wp_flag_kind
  simp only [hk]
  wp_auto
  wp_meth1
  rw [htyp]
  wp_apply wp_TypeNumField S null _ hn
  have hin : ¬ uint.Z (W64 fs.length) ≤ uint.Z i := by word
  simp only [hin, decide_false]
  wp_auto
  wp_meth1
  rw [htyp]
  wp_apply wp_TypeFieldType S null i _ ht
  wp_apply wp_TypeKind k null hkind
  wp_meth1
  rw [htyp]
  wp_apply wp_TypeFieldName S null i _ hname
  wp_apply wp_isExportedField _ ex hex
  -- the kind's bits are not `flagIndir`
  have hind : ∀ r : w64, r &&& W64 128 = W64 0 →
      (v.flag' &&& W64 416 ||| W64 k ||| r) &&& W64 128 ≠ W64 0 := by
    intro r hr
    have hkb : ∀ k : Nat, k < 27 → W64 k &&& W64 128 = W64 0 := by decide
    rw [reflect.and_or_or_and, hr, hkb k hkl, show W64 416 &&& W64 128 = W64 128 by decide]
    rw [show ∀ x : w64, x ||| W64 0 ||| W64 0 = x from fun x => by simp]
    exact h128
  cases ex
  · wp_auto
    wp_meth1
    rw [htyp]
    wp_apply wp_TypeFieldEmbedded S null i _ hemb
    cases he : go.isEmbeddedField fd
    · wp_auto
      rw [show (W64 32 ||| W64 128 ||| W64 256 : w64) = W64 416 by decide]
      rw [decide_eq_false (hind (W64 32) (by decide))]
      wp_auto
      rw [hptr]
      wp_apply wp_FieldRefAt (V := V) q i fd hq hi hfd hblank hseen
      simp only [reflect.fieldFlag, he, Bool.false_eq_true, ↓reduceIte, go.tok]
      iapply HΦ
      itrivial
    · wp_auto
      rw [show (W64 32 ||| W64 128 ||| W64 256 : w64) = W64 416 by decide]
      rw [decide_eq_false (hind (W64 64) (by decide))]
      wp_auto
      rw [hptr]
      wp_apply wp_FieldRefAt (V := V) q i fd hq hi hfd hblank hseen
      simp only [reflect.fieldFlag, he, Bool.false_eq_true, ↓reduceIte, go.tok]
      iapply HΦ
      itrivial
  · wp_auto
    rw [show (W64 32 ||| W64 128 ||| W64 256 : w64) = W64 416 by decide]
    have h0 := hind (W64 0) (by decide)
    rw [show ∀ x : w64, x ||| W64 0 = x from fun x => by simp] at h0
    rw [decide_eq_false h0]
    wp_auto
    rw [hptr]
    wp_apply wp_FieldRefAt (V := V) q i fd hq hi hfd hblank hseen
    simp only [reflect.fieldFlag, ↓reduceIte, go.tok,
      show ∀ x : w64, x ||| W64 0 = x from fun x => by simp]
    iapply HΦ
    itrivial

end proof

end Perennial
