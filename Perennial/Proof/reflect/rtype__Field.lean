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

/-- A one-element slice with its capacity cut to its length: the same memory. -/
theorem reflect.fullSlice_of_slice {s : GoSlice} {low high : w64} {dq : DFrac} {x : w64} :
    (slice.slice s w64 low high ↦*{dq} [x] : IProp GF) ⊢
      slice.fullSlice s w64 low high high ↦*{dq} [x] := by
  rw [ownSlice_unseal]; unfold ownSliceDef
  exact or_elim (pure_elim' fun h => absurd h.2 (by simp))
    ((sep_mono .rfl (pure_mono fun _ => Int.le_refl _)).trans or_intro_r)

/-- The `i`th element of the table, as a subslice. -/
theorem reflect.staticIntsVal_subslice {i : w64} (h0 : 0 ≤ sint.Z i) (h : sint.Z i < 256) :
    subslice (sint.nat i) (sint.nat (i + W64 1)) reflect.staticIntsVal = [i] := by
  have h1 : sint.nat (i + W64 1) = sint.nat i + 1 := by word
  have hl : sint.nat i < reflect.staticIntsVal.length := by
    simp only [reflect.staticIntsVal, List.length_map, List.length_range]; word
  rw [h1, subslice, List.take_add_one, List.getElem?_eq_getElem hl, List.drop_append,
    List.drop_eq_nil_of_le (by simp; omega)]
  simp only [reflect.staticIntsVal, List.getElem_map, List.getElem_range, List.length_take,
    List.length_map, List.length_range, Option.toList_some, List.nil_append]
  rw [show sint.nat i - min (sint.nat i) 256 = 0 by word, List.drop_zero]
  congr 1; word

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
  wp_start as -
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
  focus
    wp_auto
    wp_apply wp_ChooseString as %pp -
  rotate_left
  focus wp_auto
  all_goals
    wp_apply wp_ChooseString as %tag -
    wp_apply wp_ChooseUint64 as %off -
    wp_if_destruct
    · -- the shared read-only table
      have h256 : sint.Z i < 256 := Hif
      ihave ⟨-, %tb, #Hg, #Htb⟩ := reflect.isInit_access $$ Hpkg
      ihave %Hlen := ownSlice_len _ _ _ $$ Htb
      ihave %Hcap := ownSlice_wf _ _ _ $$ Htb
      have htl : sint.Z tb.len = 256 := by
        have h := Hlen.1
        rw [show reflect.staticIntsVal.length = 256 by simp [reflect.staticIntsVal]] at h
        word
      have h1' : sint.Z (i + W64 1) = sint.Z i + 1 := by word
      wp_auto
      rw [ite_eq_left ⟨hi, by omega, Int.le_refl _, by omega⟩]
      wp_auto
      ihave Hsl : ((slice.fullSlice tb w64 i (i + W64 1) (i + W64 1)) ↦*□ [i] : IProp GF) $$ []
      · icases (ownSlice_slice i (i + W64 1) tb DFrac.discard _ ⟨hi, by omega, by omega⟩).1 $$ Htb
          with ⟨-, Hm, -⟩
        rw [reflect.staticIntsVal_subslice hi h256]
        iapply reflect.fullSlice_of_slice $$ Hm
      ipersist Hsl
      rw [ite_eq_left ⟨by decide, by word⟩]
      wp_auto
      icases ownSlice_elem_acc (sint.Z (W64 0)) i _ DFrac.discard [i] (by decide) rfl $$ Hsl with ⟨He, -⟩
      ihave ⟨%b, He⟩ := reflect.w64_typedPointsto_heap _ _ _ $$ He
      wp_apply wp_StartRead $$ He
      iapply HΦ
      rw [ite_eq_left h256]
      iframe Hsl
      ipureintro
      exact ⟨rfl, rfl, rfl, by simp⟩
    · have h256 : ¬ sint.Z i < 256 := Hif
      wp_apply wp_slice_literal (V := w64) (t := go.int) _
      isplitr
      · ipureintro; rfl
      iintro %sl ⟨Hsl, -⟩
      wp_auto
      iapply HΦ
      rw [ite_eq_right h256]
      iframe Hsl
      ipureintro
      exact ⟨rfl, rfl, rfl, by simp⟩

end proof

end Perennial
