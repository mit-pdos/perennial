/-
The proof of `reflect.rtype.FieldByName`.
-/
module

public import Perennial.Spec.reflect.rtype__FieldByName
public import Perennial.Spec.reflect.rtype__Field
public import Perennial.Spec.reflect.rtype__Kind
public import Perennial.Spec.internal.reflectcore.TypeNumField
public import Perennial.Spec.internal.reflectcore.TypeFieldName
public import Perennial.Spec.internal.reflectcore.TypeFieldEmbedded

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

theorem reflect.rtype.FieldByName.wp_proof
    (wp_Kind : reflect.rtype.Kind.spec (GF := GF) (hG := hG))
    (wp_TypeNumField : internal.reflectcore.TypeNumField.spec (GF := GF) (hG := hG))
    (wp_TypeFieldName : internal.reflectcore.TypeFieldName.spec (GF := GF) (hG := hG))
    (wp_Field : reflect.rtype.Field.spec (GF := GF) (hG := hG))
    (wp_TypeFieldEmbedded : internal.reflectcore.TypeFieldEmbedded.spec (GF := GF) (hG := hG)) :
    reflect.rtype.FieldByName.spec (GF := GF) (hG := hG) := by
  constructor
  · intro S fs _ _ fd ex l i hfs hi hfd hne hfirst hex
    have hu : _root_.Perennial.underlying S = go.StructType fs := go.is_underlying
    have hm : go.layoutModelled S = false := go.NotLayoutModelled.not_layout_modelled
    have hil : sint.nat i < fs.length := lookup_lt_Some hfd
    have hn : go.typeQuery .numField S 0 = some #(W64 fs.length) := by simp [go.typeQuery, hu, hm]
    wp_start as #Hinit
    wp_auto
    wp_apply wp_Kind (T := S) (u := go.StructType fs) 25 l rfl
    simp only [hne, decide_false]
    wp_auto
    ihave HI : (∃ (j : w64) (b : Bool), "i" ∷ i_ptr ↦ j ∗ "hasEmbeds" ∷ hasEmbeds_ptr ↦ b ∗
        "%Hj" ∷ ⌜0 ≤ sint.Z j ∧ sint.Z j ≤ sint.Z i⌝ : IProp GF) $$ [i hasEmbeds]
    · iexists W64 0, false
      iframe
      ipureintro
      word
    wp_for HI
    wp_apply wp_TypeNumField S l _ hn
    have hlt : sint.Z j < sint.Z (W64 (fs.length : Int)) := by word
    simp only [decide_eq_true hlt, _root_.decide_true, ↓reduceIte]
    wp_auto
    list_elem fs (sint.nat j) as f
    have hat : go.listAt fs (sint.Z j) = some f := by
      simp only [go.listAt, Hj.1, ↓reduceIte]; exact Hf_lookup
    wp_apply wp_TypeFieldName S l j #(go.fieldNameOf f) (by simp [go.typeQuery, hu, hm, hat])
    by_cases hji : j = i
    · subst hji
      obtain rfl : f = fd := by rw [hfd] at Hf_lookup; exact (Option.some.inj Hf_lookup).symm
      simp only [_root_.decide_true]
      wp_auto
      wp_apply wp_Field f ex l j hfs hi hfd hex as %sf ⟨%hsf, Hidx⟩
      wp_for_post
      iapply HΦ
      iframe Hidx
      ipureintro
      exact hsf
    · have hlti : sint.nat j < sint.nat i := by word
      have hnm : go.fieldNameOf f ≠ go.fieldNameOf fd :=
        hfirst f (List.mem_of_getElem? (by rw [List.getElem?_take_of_lt hlti]; exact Hf_lookup))
      simp only [hnm, decide_false]
      wp_auto
      wp_apply wp_TypeFieldEmbedded S l j #(go.isEmbeddedField f) (by simp [go.typeQuery, hu, hm, hat])
      cases go.isEmbeddedField f
      all_goals
        wp_auto
        wp_for_post
        iframe
        iexists j + W64 1, _
        iframe
        ipureintro
        word
  · intro S fs _ _ l name hfs habs
    have hu : _root_.Perennial.underlying S = go.StructType fs := go.is_underlying
    have hm : go.layoutModelled S = false := go.NotLayoutModelled.not_layout_modelled
    have hn : go.typeQuery .numField S 0 = some #(W64 fs.length) := by simp [go.typeQuery, hu, hm]
    wp_start as #Hinit
    wp_auto
    wp_apply wp_Kind (T := S) (u := go.StructType fs) 25 l rfl
    by_cases hnm : name = go!""
    · simp only [hnm, _root_.decide_true]
      wp_auto
      iapply HΦ
      itrivial
    have habs := habs.resolve_left hnm
    simp only [hnm, decide_false]
    wp_auto
    ihave HI : (∃ j : w64, "i" ∷ i_ptr ↦ j ∗
        "%Hj" ∷ ⌜0 ≤ sint.Z j ∧ sint.Z j ≤ fs.length⌝ : IProp GF) $$ [i]
    · iexists W64 0
      iframe
      ipureintro
      word
    wp_for HI
    wp_apply wp_TypeNumField S l _ hn
    have hlenZ : sint.Z (W64 (fs.length : Int)) = fs.length := by word
    wp_if_destruct
    · have hlt : sint.Z j < fs.length := by
        have : sint.Z j < sint.Z (W64 (fs.length : Int)) := of_decide_eq_true (go.intoVal_inj Hif)
        omega
      list_elem fs (sint.nat j) as f
      have hat : go.listAt fs (sint.Z j) = some f := by
        simp only [go.listAt, Hj.1, ↓reduceIte]; exact Hf_lookup
      obtain ⟨hfn, hfe⟩ := habs f (List.mem_of_getElem? Hf_lookup)
      wp_apply wp_TypeFieldName S l j #(go.fieldNameOf f) (by simp [go.typeQuery, hu, hm, hat])
      simp only [hfn, decide_false]
      wp_auto
      wp_apply wp_TypeFieldEmbedded S l j #false (by simp [go.typeQuery, hu, hm, hat, hfe])
      wp_for_post
      iframe
      iexists j + W64 1
      iframe
      ipureintro
      word
    · have hnlt : ¬ sint.Z j < sint.Z (W64 (fs.length : Int)) :=
        fun hp => Hif (by rw [decide_eq_true hp])
      simp only [decide_eq_false hnlt, Bool.false_eq_true, ↓reduceIte]
      wp_auto
      iapply HΦ
      itrivial

end proof

end Perennial
