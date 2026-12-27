/-
The proof of `internal.reflectcore.mapEntries`.
-/
module

public import Perennial.Spec.internal.reflectcore.mapEntries_

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : internal.reflectcore.Assumptions]

theorem internal.reflectcore.mapEntries.wp_proof :
    internal.reflectcore.mapEntries.spec (GF := GF) (hG := hG) := by
  intro K V _ _ _ _ _ _ _ Kt Vt _ _ m dq E
  wp_start as Hm
  wp_auto
  unfold reflect.ownMapOrNil
  icases Hm with (Hm | %hm)
  · wp_apply (wp_map_for_range (fun ks i => iprop(
        ∃ (ksl vsl : GoSlice) (es : List (reflect.MapEntry K V Loc)),
        "keys" ∷ keys_ptr ↦ ksl ∗ "elems" ∷ elems_ptr ↦ vsl ∗
        "Hks" ∷ ksl ↦* es.map (fun e => interface.mkOk (go.PointerType Kt) #e.keyH) ∗
        "Hkcap" ∷ ownSliceCap GoInterface ksl (DFrac.own 1) ∗
        "Hvs" ∷ vsl ↦* es.map (fun e => interface.mkOk (go.PointerType Vt) #e.elemH) ∗
        "Hvcap" ∷ ownSliceCap GoInterface vsl (DFrac.own 1) ∗
        "Hes" ∷ ([∗list] e ∈ es, e.keyH ↦ e.key ∗ e.elemH ↦ e.elem) ∗
        "%Hes" ∷ ⌜es.map (·.key) = ks.take i.toNat ∧
          (∀ e ∈ es, E !! e.key = some e.elem) ∧ 0 ≤ i⌝))) $$ Hm
    iintro %ks %Hks
    obtain ⟨Hmem, Hsize, Hnd⟩ := Hks
    isplitl [keys elems]
    · iexists slice.nil, slice.nil, []
      simp only [List.map_nil]
      iframe keys elems
      isplitl []; · iapply ownSlice_nil
      isplitl []; · iapply ownSliceCap_nil
      isplitl []; · iapply ownSlice_nil
      isplitl []; · iapply ownSliceCap_nil
      isplitl []; · unfold named; iapply BigSepL.bigSepL_nil.2; itrivial
      ipureintro
      exact ⟨by simp, by simp, by omega⟩
    isplitr
    · imodintro
      iintro %i %key %x ⟨%Hk, %Hx⟩ ⟨%ksl, %vsl, %es, HI⟩
      iNamed HI
      obtain ⟨Hkeys, Hlook, Hi⟩ := Hes
      wp_auto
      wp_apply wp_slice_literal (V := GoInterface) [interface.mkOk (go.PointerType Kt) #k_ptr]
      isplitr
      · ipureintro; rfl
      iintro %sl2 ⟨Hsl2, -⟩
      wp_apply wp_slice_append $$ [$Hks $Hkcap $Hsl2] as %ksl' ⟨Hks, Hkcap, -⟩
      wp_apply wp_slice_literal (V := GoInterface) [interface.mkOk (go.PointerType Vt) #e_ptr]
      isplitr
      · ipureintro; rfl
      iintro %sl3 ⟨Hsl3, -⟩
      wp_apply wp_slice_append $$ [$Hvs $Hvcap $Hsl3] as %vsl' ⟨Hvs, Hvcap, -⟩
      unfold forMapPostcondition
      iright; ileft
      isplitr
      · ipureintro; rfl
      iexists ksl', vsl', es ++ [⟨key, x, k_ptr, e_ptr⟩]
      simp only [List.map_append, List.map_cons, List.map_nil]
      iframe keys elems Hks Hkcap Hvs Hvcap
      isplitl [Hes k e]
      · iapply BigSepL.bigSepL_append.2
        iframe Hes
        iapply BigSepL.bigSepL_singleton.2
        iframe
      ipureintro
      refine ⟨?_, ?_, by omega⟩
      · rw [Hkeys, show (i + 1).toNat = i.toNat + 1 by omega, List.take_add_one, Hk]; rfl
      · intro e he
        rcases List.mem_append.1 he with he | he
        · exact Hlook e he
        · obtain rfl := List.mem_singleton.1 he
          exact Hx
    · iintro ⟨%ksl, %vsl, %es, HI⟩ Hm
      iNamed HI
      obtain ⟨Hkeys, Hlook, -⟩ := Hes
      rw [show ((GMap.size E : Nat) : Int).toNat = ks.length by omega, List.take_length] at Hkeys
      wp_auto
      iapply HΦ
      isplitl [Hm]
      · ileft; iexact Hm
      iframe Hks Hvs Hes
      ipureintro
      refine ⟨by rw [Hkeys]; exact Hnd, fun k x => ⟨?_, fun h => ?_⟩⟩
      · rintro ⟨e, he, rfl, rfl⟩
        exact Hlook e he
      · have hk : k ∈ es.map (·.key) := by rw [Hkeys, Hmem, h]; rfl
        obtain ⟨e, he, rfl⟩ := List.mem_map.1 hk
        exact ⟨e, he, rfl, Option.some.inj ((Hlook e he).symm.trans h)⟩
  · obtain ⟨rfl, rfl⟩ := hm
    rw [recv_eq_func_mk]
    wp_auto
    ispecialize HΦ $$ %slice.nil %slice.nil %([] : List (reflect.MapEntry K V Loc))
    iapply HΦ
    simp only [List.map_nil]
    isplitl []
    · iright; ipureintro; simp
    isplitl []
    · ipureintro
      refine ⟨by simp, fun k x => ⟨?_, fun h => ?_⟩⟩
      · rintro ⟨e, he, -⟩; cases he
      · rw [GMap.lookup_empty] at h; cases h
    isplitl []; · iapply ownSlice_nil
    isplitl []; · iapply ownSlice_nil
    iapply BigSepL.bigSepL_nil.2
    itrivial

end proof

end Perennial
