/-
The proof of `reflect.MapEntries`.
-/
module

public import Perennial.Spec.reflect.MapEntries
public import Perennial.Spec.reflect.flag__kind
public import Perennial.Spec.reflect.Value__mapData
public import Perennial.Spec.reflect.copyVal
public import Perennial.Spec.internal.reflectcore.TypeKey
public import Perennial.Spec.internal.reflectcore.TypeElem
public import Perennial.Spec.internal.reflectcore.TypeKind
public import Perennial.Spec.internal.reflectcore.MapEntries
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

/-- `flag.ro()`. -/
theorem reflect.wp_flag_ro (f : w64) :
    {{ (True : IProp GF) }}
      (App (Val (f @!! reflect.flag.ty @!! go!"ro")) (Val #()))
    {{ RET #(reflect.flagRo f); True }} := by
  haveI : go.NotInterface go.uintptr := ⟨by simp [go.uintptr]⟩
  wp_start
  wp_auto
  unfold reflect.flagRo
  by_cases h : f &&& W64 96 = W64 0
  · simp only [h, decide_true, ↓reduceIte]
    wp_auto
    iapply HΦ
    itrivial
  · simp only [h, decide_false, ↓reduceIte]
    unfold reflect.flagStickyRO
    wp_auto
    iapply HΦ
    itrivial

theorem reflect.flagRo_cases (f : w64) : reflect.flagRo f = W64 0 ∨ reflect.flagRo f = W64 32 := by
  unfold reflect.flagRo; split
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem reflect.MapEntries.wp_proof
    (wp_flag_kind : reflect.flag.kind.spec (GF := GF) (hG := hG))
    (wp_mapData : reflect.Value.mapData.spec (GF := GF) (hG := hG))
    (wp_copyVal : reflect.copyVal.spec (GF := GF) (hG := hG))
    (wp_TypeKey : internal.reflectcore.TypeKey.spec (GF := GF) (hG := hG))
    (wp_TypeElem : internal.reflectcore.TypeElem.spec (GF := GF) (hG := hG))
    (wp_TypeKind : internal.reflectcore.TypeKind.spec (GF := GF) (hG := hG))
    (wp_MapEntries : internal.reflectcore.MapEntries.spec (GF := GF) (hG := hG)) :
    reflect.MapEntries.spec (GF := GF) (hG := hG) := by
  haveI : go.NotInterface go.uintptr := ⟨by simp [go.uintptr]⟩
  intro K V _ _ _ _ _ _ _ M Kt Vt _ _ _ _ _ _ kk kv nk nv dk dv v m dq dqm E hkk hkv hdk hdv
  have hU : _root_.Perennial.underlying M = go.MapType Kt Vt := go.is_underlying
  have hm : go.layoutModelled M = false := go.NotLayoutModelled.not_layout_modelled
  have hq1 : go.typeQuery .key M 0 = some #(go.tok Kt) := by simp [go.typeQuery, hU, hm]
  have hq2 : go.typeQuery .elem M 0 = some #(go.tok Vt) := by simp [go.typeQuery, hU, hm]
  haveI : Kt ↓u _root_.Perennial.underlying Kt := ⟨rfl⟩
  haveI : Vt ↓u _root_.Perennial.underlying Vt := ⟨rfl⟩
  wp_start as ⟨Hv, Hm⟩
  ihave %hv := reflect.Value.holds_kind (u := go.MapType Kt Vt) (k := 21) rfl $$ Hv
  obtain ⟨htyp, hk, -⟩ := hv
  unfold go.tok at htyp hq1 hq2
  wp_auto
  wp_apply wp_flag_kind
  simp only [hk]
  wp_auto
  wp_meth1
  rw [htyp]
  wp_apply wp_TypeKey M null _ hq1
  wp_apply wp_TypeElem M null _ hq2
  wp_apply wp_mapData v m dq $$ [$Hv] as Hv
  wp_apply wp_MapEntries Kt Vt #null #null m dqm E $$ [$Hm] as %ksl %esl %es ⟨Hm, %hes, Hks, Hvs, Hcells⟩
  wp_apply reflect.wp_flag_ro
  wp_apply wp_TypeKind kk null hkk
  wp_apply reflect.wp_flag_ro
  wp_apply wp_TypeKind kv null hkv
  ihave %Hkl := ownSlice_len _ _ _ $$ Hks
  ihave %Hvl := ownSlice_len _ _ _ $$ Hvs
  simp only [List.length_map] at Hkl Hvl
  rename_i ui_ptr
  irename : (ui_ptr ↦ (zero_val w64) : IProp GF) => ui
  ihave IH : iprop(∃ (n j : w64) (ks' vs' : GoSlice) (es' : List (reflect.MapEntry K V Value)),
      "i" ∷ i_ptr ↦ n ∗ "ui" ∷ ui_ptr ↦ j ∗
      "keys" ∷ keys_ptr ↦ ks' ∗ "values" ∷ values_ptr ↦ vs' ∗
      "Hks'" ∷ ks' ↦* es'.map (·.keyH) ∗ "Hkcap" ∷ ownSliceCap Value ks' (DFrac.own 1) ∗
      "Hvs'" ∷ vs' ↦* es'.map (·.elemH) ∗ "Hvcap" ∷ ownSliceCap Value vs' (DFrac.own 1) ∗
      "Hout" ∷ ([∗list] e ∈ es',
        reflect.ownMapEntry Kt Vt v.flag' (DFrac.own 1) (DFrac.own 1) e) ∗
      "Hcells" ∷ ([∗list] e ∈ es.drop (sint.nat n), e.keyH ↦ e.key ∗ e.elemH ↦ e.elem) ∗
      "%Hn" ∷ ⌜(0 ≤ sint.Z n ∧ sint.Z n ≤ es.length) ∧ es'.map (fun e => (e.key, e.elem)) =
        (es.take (sint.nat n)).map (fun e => (e.key, e.elem))⌝)
      $$ [i ui keys values Hcells]
  · iexists W64 0, _, slice.nil, slice.nil, []
    rw [show sint.nat (W64 0) = 0 from rfl, List.drop_zero, List.take_zero]
    simp only [List.map_nil]
    iframe i ui keys values Hcells
    isplitl []; · iapply ownSlice_nil
    isplitl []; · iapply ownSliceCap_nil
    isplitl []; · iapply ownSlice_nil
    isplitl []; · iapply ownSliceCap_nil
    isplitl []; · unfold named; iapply BigSepL.bigSepL_nil.2; itrivial
    ipureintro
    exact ⟨⟨by word, by word⟩, by simp⟩
  unfold reflect.copyVal.spec go.tok at wp_copyVal
  wp_for IH
  obtain ⟨Hi, Hpairs⟩ := Hn
  split
  · rename_i Hif
    replace Hif : sint.Z n < sint.Z ksl.len := of_decide_eq_true Hif
    have Hlt : sint.nat n < es.length := by word
    obtain ⟨e, He⟩ : ∃ e, es[sint.nat n]? = some e := ⟨_, List.getElem?_eq_getElem Hlt⟩
    have Hdrop : es.drop (sint.nat n) = e :: es.drop (sint.nat n + 1) := by
      rw [List.drop_eq_getElem_cons Hlt]
      congr 1
      rw [List.getElem?_eq_getElem Hlt] at He
      exact Option.some.inj He
    have Hifv : sint.Z n < sint.Z esl.len := by word
    have Hsucc : sint.nat (n + W64 1) = sint.nat n + 1 := by word
    rw [Hdrop]
    icases BigSepL.bigSepL_cons.1 $$ Hcells with ⟨⟨Hk, Hv1⟩, Hcells⟩
    wp_auto
    rw [ite_eq_left ⟨Hi.1, Hif⟩]
    wp_apply wp_load_slice_index ksl (sint.Z n) _ _ (interface.mkOk (go.PointerType Kt) #e.keyH)
      Hi.1 $$ [Hks] as Hks
    · iframe; ipureintro; rw [List.getElem?_map]; exact congrArg _ He
    rw [ite_eq_left ⟨Hi.1, Hif⟩]
    wp_apply wp_load_slice_index ksl (sint.Z n) _ _ (interface.mkOk (go.PointerType Kt) #e.keyH)
      Hi.1 $$ [Hks] as Hks
    · iframe; ipureintro; rw [List.getElem?_map]; exact congrArg _ He
    wp_apply wp_copyVal kk nk dk _ e.keyH e.key hkk hdk (reflect.flagRo_cases _) $$ [$Hk]
      as %vk ⟨Hvk, %hvk⟩
    wp_apply wp_slice_literal (V := Value) [vk]
    isplitr
    · ipureintro; rfl
    iintro %sl2 ⟨Hsl2, -⟩
    wp_apply wp_slice_append $$ [$«Hks'» $Hkcap $Hsl2] as %ks'' ⟨Hks', Hkcap, -⟩
    rw [ite_eq_left ⟨Hi.1, Hifv⟩]
    wp_apply wp_load_slice_index esl (sint.Z n) _ _ (interface.mkOk (go.PointerType Vt) #e.elemH)
      Hi.1 $$ [Hvs] as Hvs
    · iframe; ipureintro; rw [List.getElem?_map]; exact congrArg _ He
    wp_apply wp_copyVal kv nv dv _ e.elemH e.elem hkv hdv (reflect.flagRo_cases _) $$ [$Hv1]
      as %vv ⟨Hvv, %hvv⟩
    wp_apply wp_slice_literal (V := Value) [vv]
    isplitr
    · ipureintro; rfl
    iintro %sl3 ⟨Hsl3, -⟩
    wp_apply wp_slice_append $$ [$«Hvs'» $Hvcap $Hsl3] as %vs'' ⟨Hvs', Hvcap, -⟩
    wp_for_post
    iframe
    iexists (n + W64 1), n, ks'', vs'', es' ++ [⟨e.key, e.elem, vk, vv⟩]
    rw [Hsucc]
    simp only [List.map_append, List.map_cons, List.map_nil]
    iframe
    isplitl
    · iapply BigSepL.bigSepL_singleton.2
      unfold reflect.ownMapEntry
      iframe
      ipureintro; exact ⟨hvk, hvv⟩
    ipureintro
    refine ⟨⟨by word, by word⟩, ?_⟩
    rw [Hpairs, List.take_add_one, He]
    simp
  · rename_i Hif
    replace Hif : ¬ sint.Z n < sint.Z ksl.len := fun h => Hif (decide_eq_true h)
    have Hall : sint.nat n = es.length := by word
    rw [Hall, List.take_length] at Hpairs
    wp_auto
    iapply HΦ
    iframe
    ipureintro
    exact reflect.isEntries_congr Hpairs hes

end proof

end Perennial
