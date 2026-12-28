/-
The proof of `internal.fmtsort.Sort`.
-/
module

public import Perennial.Spec.internal.fmtsort.Sort
public import Perennial.Spec.reflect.MapEntries
public import Perennial.Spec.reflect.Value__Len
public import Perennial.Spec.reflect.Value__Type
public import Perennial.Spec.reflect.rtype__Kind
public import Perennial.Spec.slices.SortStableFunc
public import Perennial.Proof.internal.fmtsort.SortLemmas
public import Perennial.Golang.Theory.SliceBounds

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : internal.fmtsort.Assumptions]

theorem internal.fmtsort.Sort.wp_proof
    (wp_Type : reflect.Value.Type.spec (GF := GF) (hG := hG))
    (wp_rtype_Kind : reflect.rtype.Kind.spec (GF := GF) (hG := hG))
    (wp_Len : reflect.Value.Len.spec (GF := GF) (hG := hG))
    (wp_MapEntries : reflect.MapEntries.spec (GF := GF) (hG := hG))
    (wp_SortStableFunc : slices.SortStableFunc.spec (GF := GF) (hG := hG)) :
    internal.fmtsort.Sort.spec (GF := GF) (hG := hG) := by
  intro K V _ _ _ _ _ _ _ M Kt Vt _ _ _ _ _ _ lt SWO kk kv nk nv dk dv mapValue m dq dqm E
    hcmp hkk hkv hdk hdv
  have hmk : go.kindOf (go.MapType Kt Vt) = some 21 := rfl
  wp_start as ⟨Hv, Hm⟩
  ihave %hv := reflect.Value.holds_kind (u := go.MapType Kt Vt) hmk $$ Hv
  obtain ⟨htyp, hk, hmeth⟩ := hv
  have hne : mapValue.flag' ≠ W64 0 := by
    intro h0
    rw [h0] at hk
    have h21 : (W64 21 : w64) = W64 0 := hk.symm.trans BitVec.zero_and
    exact absurd h21 (by decide)
  wp_auto
  wp_apply wp_Type mapValue hne hmeth
  rw [htyp]
  unfold go.tok
  wp_apply wp_rtype_Kind (T := M) (u := go.MapType Kt Vt) 21 null hmk
  wp_apply wp_Len.2 (M := M) (Kt := Kt) (Vt := Vt) mapValue m dq dqm E $$ [$Hv $Hm] as ⟨Hv, Hm, %hs⟩
  wp_apply wp_slice_make3 (V := internal.fmtsort.KeyValue) (W64 0) (W64 (GMap.size E))
    ⟨by word, by word⟩ as %sl0 ⟨Hs, Hcap, -⟩
  ihave Hcap := ownSliceCapZero_ownSliceCap _ $$ Hcap
  wp_apply wp_MapEntries (M := M) (Kt := Kt) (Vt := Vt) kk kv nk nv dk dv mapValue m dq dqm E
    hkk hkv hdk hdv $$ [$Hv $Hm] as %ksl %vsl %es ⟨Hv, Hm, %hes, Hks, Hvs, Hes⟩
  ihave %Hkl := ownSlice_len _ _ _ $$ Hks
  ihave %Hvl := ownSlice_len _ _ _ $$ Hvs
  simp only [List.length_map] at Hkl Hvl
  have hlen := internal.fmtsort.isEntries_length hes
  rename_i ui_ptr
  irename : (ui_ptr ↦ (zero_val w64) : IProp GF) => ui
  ihave IH : iprop(∃ (n j : w64) (sl : GoSlice),
      "i" ∷ i_ptr ↦ n ∗ "ui" ∷ ui_ptr ↦ j ∗ "sorted" ∷ sorted_ptr ↦ sl ∗
      "Hsl" ∷ sl ↦* (es.take (sint.nat n)).map internal.fmtsort.entryKV ∗
      "Hcap" ∷ ownSliceCap internal.fmtsort.KeyValue sl (DFrac.own 1) ∗
      "%Hn" ∷ ⌜0 ≤ sint.Z n ∧ sint.Z n ≤ es.length⌝) $$ [i ui sorted Hs Hcap]
  · iexists W64 0, _, sl0
    rw [show sint.nat (W64 0) = 0 from rfl, List.take_zero]
    iframe i ui sorted Hcap
    isplitl [Hs]
    · unfold named; iExactEq Hs; rfl
    ipureintro
    exact ⟨by word, by word⟩
  wp_for IH
  by_cases Hif : sint.Z n < sint.Z ksl.len
  · simp only [Hif, decide_true, ↓reduceIte]
    wp_auto
    have Hlt : sint.nat n < es.length := by word
    obtain ⟨e, He⟩ : ∃ e, es[sint.nat n]? = some e := ⟨_, List.getElem?_eq_getElem Hlt⟩
    have Hifv : sint.Z n < sint.Z vsl.len := by word
    have Hsucc : sint.nat (n + W64 1) = sint.nat n + 1 := by word
    rw [ite_eq_left ⟨Hn.1, Hif⟩]
    wp_apply wp_load_slice_index ksl (sint.Z n) _ _ e.keyH Hn.1 $$ [Hks] as Hks
    · iframe; ipureintro; rw [List.getElem?_map]; exact congrArg _ He
    rw [ite_eq_left ⟨Hn.1, Hif⟩]
    wp_apply wp_load_slice_index ksl (sint.Z n) _ _ e.keyH Hn.1 $$ [Hks] as Hks
    · iframe; ipureintro; rw [List.getElem?_map]; exact congrArg _ He
    rw [ite_eq_left ⟨Hn.1, Hifv⟩]
    wp_apply wp_load_slice_index vsl (sint.Z n) _ _ e.elemH Hn.1 $$ [Hvs] as Hvs
    · iframe; ipureintro; rw [List.getElem?_map]; exact congrArg _ He
    wp_apply wp_slice_literal (V := internal.fmtsort.KeyValue) [internal.fmtsort.entryKV e]
    isplitr
    · ipureintro; rfl
    iintro %sl2 ⟨Hsl2, -⟩
    wp_apply wp_slice_append $$ [$Hsl $Hcap $Hsl2] as %sl' ⟨Hsl, Hcap, -⟩
    wp_for_post
    iframe
    iexists (n + W64 1), n, sl'
    rw [Hsucc, List.take_add_one, He, List.map_append]
    iframe
    ipureintro
    exact ⟨by word, by word⟩
  simp only [Hif, decide_false, Bool.false_eq_true, ↓reduceIte]
  rw [show sint.nat n = es.length by word, List.take_length]
  -- (`wp_auto` makes no progress from here)
  wp_pures
  -- the slice of the keys is owned, so it is shorter than the address space
  have hcell : ∀ (l : Loc) (v : reflect.Value), typedPointsto (GF := GF) l v (DFrac.own 1) ⊢
      (heapPointsto (structFieldRef reflect.Value go!"typ_" l) (DFrac.own 1) #v.typ_' : IProp GF) := by
    intro l v
    refine (typedPointsto_split l v _).trans ?_
    simp only [TypedPointsto.typedPointstoDef]
    exact sep_elim_left.trans (typedPointsto_split _ _ _)
  icases ownSlice_length_lt_maxAddr_of_fields _ _ hcell ksl _ $$ Hks with %Hkb
  rw [List.length_map] at Hkb
  imod internal.fmtsort.entries_persist _ _ _ _ _ es $$ Hes with ⟨Hes, #Hkeys⟩
  ihave %hinj := internal.fmtsort.keysHeld_inj Kt es $$ Hkeys
  wp_auto
  wp_apply wp_SortStableFunc.2 (E := internal.fmtsort.KeyValue) (Et := internal.fmtsort.KeyValue.ty)
    (fun x y => lt (internal.fmtsort.keyOf es x) (internal.fmtsort.keyOf es y))
    (fun kv => ∃ e ∈ es, internal.fmtsort.entryKV e = kv) (S := internal.fmtsort.SortedMap.ty)
    sl _ (es.map internal.fmtsort.entryKV) (internal.fmtsort.strictWeakOrder_comap _ SWO)
    $$ [Hsl] as %xs' ⟨Hsl, %hperm, %hsorted, -⟩
  · iframe Hsl
    iframe #
    isplitr
    · ipureintro; rw [List.length_map]; simp only [maxAddr] at Hkb; omega
    isplitl
    · unfold named slices.cmpImplementsOn
      iintro %x %y
      wp_start_folded as %hD
      obtain ⟨⟨ex, hex, hx, hkx⟩, ⟨ey, hey, hy, hky⟩⟩ :=
        And.intro (internal.fmtsort.keyOf_spec hD.1) (internal.fmtsort.keyOf_spec hD.2)
      subst hx hy
      ihave #Hx := internal.fmtsort.keysHeld_mem hex $$ Hkeys
      ihave #Hy := internal.fmtsort.keysHeld_mem hey $$ Hkeys
      wp_auto
      wp_apply hcmp ex.keyH ey.keyH DFrac.discard DFrac.discard ex.key ey.key $$ []
        as %r ⟨-, -, %hr⟩
      · iframe #
      iapply HΦ
      ipureintro
      show sint.Z r < 0 ↔ lt (internal.fmtsort.keyOf es (internal.fmtsort.entryKV ex))
        (internal.fmtsort.keyOf es (internal.fmtsort.entryKV ey))
      rw [hkx, hky]
      exact hr.1
    · ipureintro
      intro x hx
      exact List.mem_map.1 hx
  obtain ⟨es', hp, rfl⟩ := internal.fmtsort.perm_of_map internal.fmtsort.entryKV hperm es rfl
  ispecialize HΦ $$ %sl %es'
  iapply HΦ
  iframe Hv Hm Hsl
  isplitr
  · ipureintro; exact internal.fmtsort.isEntries_perm hp hes
  isplitr
  · ipureintro
    intro i j ei ej hi hj hij hlt
    refine hsorted i j (internal.fmtsort.entryKV ei) (internal.fmtsort.entryKV ej)
      (by rw [List.getElem?_map, hi]; rfl) (by rw [List.getElem?_map, hj]; rfl) hij ?_
    rw [internal.fmtsort.keyOf_entry hinj (hp.mem_iff.2 (List.mem_of_getElem? hj)),
      internal.fmtsort.keyOf_entry hinj (hp.mem_iff.2 (List.mem_of_getElem? hi))]
    exact hlt
  iapply (BigSepL.bigSepL_perm hp).1 $$ Hes

end proof

end Perennial
