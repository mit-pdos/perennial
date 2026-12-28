/-
`fmt.Sprintf` with `%v` and `%+v` of values printed by reflection: a map of string slices, and an
`atomic.Value` (a struct with one field, `v`) and a pointer to one. The outputs are those of go1.26.11:

    md := map[string][]string{"b": nil, "a": {"x", "y"}}
    fmt.Sprintf("md %+v", md)  // md map[a:[x y] b:[]]
    fmt.Sprintf("md %v", md)   // md map[a:[x y] b:[]]
    var z atomic.Value
    fmt.Sprintf("%+v", z)      // {v:<nil>}
    fmt.Sprintf("%+v", &z)     // &{v:<nil>}
-/
module

public import Perennial.Proof.fmt.Results

@[expose] public section

noncomputable section

namespace Perennial
namespace FmtSprintfTreeTest

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open Perennial.fmt

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt reflectExt]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [fmt_sem : fmt.Assumptions] [atomic_sem : sync.atomic.Assumptions]

abbrev mdTy : go.GoType := go.MapType go.string (go.SliceType go.string)

/-- `map[string][]string{"a": {"x", "y"}, "b": nil}`, under `%v` and `%+v`. -/
theorem sprintf_md (plus : Bool) (m : Loc) (dq dqm dqs : DFrac) (sl s : GoSlice) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.fmt ∗ sl ↦*{dq} [interface.mkOk mdTy #m] ∗
        m ↦${dqm} (<[go!"b" := slice.nil]> (<[go!"a" := s]> (∅ : GMap GoString GoSlice))) ∗
        s ↦*{dqs} [go!"x", go!"y"] }}
      (App (App (Val (@! fmt.Sprintf)) (Val #(go!"md " ++ if plus then go!"%+v" else go!"%v"))) (Val #sl))
    {{ RET #(go!"md map[a:[x y] b:[]]"); True }} := by
  haveI : go.NotLayoutModelled mdTy := ⟨rfl⟩
  have hT : NoMethodType mdTy := by
    refine ⟨by unfold SwitchType reflect.Value.ty; simp [go.bool, go.float32, go.float64, go.complex64,
      go.complex128, go.int, go.int8, go.int16, go.int32, go.int64, go.uint, go.uint8, go.uint16,
      go.uint32, go.uint64, go.uintptr, go.string], rfl, ?_, ?_, ?_⟩
    all_goals go_type_set
  obtain ⟨R, hR, h⟩ := holds_mapStringSlice (GF := GF) (M := mdTy) hT.2.2 m dqm dqs
    (<[go!"b" := slice.nil]> (<[go!"a" := s]> (∅ : GMap GoString GoSlice)))
    [(go!"a", s, [go!"x", go!"y"]), (go!"b", slice.nil, [])]
    (by
      rw [GMap.map_size_insert_None _ _ _ (by
          rw [GMap.lookup_insert_ne _ _ (by decide)]; exact GMap.lookup_empty _),
        GMap.map_size_insert_None _ _ _ (GMap.lookup_empty _), GMap.map_size_empty]
      decide)
    (by
      intro k v
      rw [GMap.lookup_insert_Some, GMap.lookup_insert_Some, GMap.lookup_empty]
      simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact Or.inr ⟨by decide, Or.inl ⟨rfl, rfl⟩⟩
        · exact Or.inl ⟨rfl, rfl⟩
      · rintro (⟨rfl, rfl⟩ | ⟨-, ⟨rfl, rfl⟩ | ⟨-, h⟩⟩)
        · exact Or.inr ⟨rfl, rfl⟩
        · exact Or.inl ⟨rfl, rfl⟩
        · cases h)
    (by
      refine List.pairwise_cons.2 ⟨fun b hb => ?_, List.pairwise_singleton _ _⟩
      obtain rfl := List.mem_singleton.1 hb
      exact List.Lex.rel (by decide))
  iintro %Φ ⟨#Hpkg, Hsl, Hm, Hs⟩ HΦ
  iapply (fmt.wp_Sprintf_tree plus go!"md " _ (by decide) rfl (T := mdTy) ⟨Loc, m⟩ _ R sl dq hT
    (by rw [show _root_.Perennial.underlying mdTy = mdTy from go.is_underlying]; rfl)
    (by simp [Tree.At, Tree.AtEntries, Tree.AtAll]) h) $$ [Hsl Hm Hs]
  · iframe Hsl
    isplitr
    · iexact Hpkg
    iapply hR.2
    isplitl [Hm]
    · unfold reflect.ownMapOrNil
      ileft
      iexact Hm
    iapply BigSepL.bigSepL_cons.2
    iframe Hs
    iapply BigSepL.bigSepL_singleton.2
    iapply ownSlice_nil
  inext
  iintro -
  rw [show go!"md " ++ Tree.textV plus (.map ([(go!"a", s, [go!"x", go!"y"]), (go!"b", slice.nil, [])].map
    fun e => (.str e.1, .slice (e.2.2.map .str)))) = go!"md map[a:[x y] b:[]]" by
      simp [Tree.textV, Tree.texts, Tree.entryTexts, spaced]]
  iapply HΦ
  itrivial

/-- An `atomic.Value` in which nothing was stored, under `%+v`: the field's name is printed. -/
theorem sprintf_plus_struct (dq : DFrac) (sl : GoSlice) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.fmt ∗
        sl ↦*{dq} [interface.mkOk sync.atomic.Value.ty #(sync.atomic.Value.mk interface.nil)] }}
      (App (App (Val (@! fmt.Sprintf)) (Val #(go!"%+v"))) (Val #sl))
    {{ RET #(go!"{v:<nil>}"); True }} := by
  haveI : go.NotLayoutModelled go.any := ⟨rfl⟩
  obtain ⟨R, hR, h⟩ := holds_atomicValue (GF := GF) interface.nil .nil iprop(emp)
    (HoldsTree.nil (T := go.any) interface.nil rfl)
  iintro %Φ ⟨#Hpkg, Hsl⟩ HΦ
  iapply (fmt.wp_Sprintf_tree true [] go!"%+v" (by simp) rfl (T := sync.atomic.Value.ty) _ _ R sl dq
    (noMethodType_atomicValue (GF := GF))
    (by rw [show _root_.Perennial.underlying sync.atomic.Value.ty =
      go.StructType sync.atomic.Value.fields from go.is_underlying]; rfl)
    (by simp [Tree.At, Tree.AtFields]) h) $$ [Hsl]
  · iframe Hsl
    isplitr
    · iexact Hpkg
    iapply hR.2
    itrivial
  inext
  iintro -
  rw [show [] ++ Tree.textV true (.struct [(go!"v", .nil)]) = go!"{v:<nil>}" by
    simp [Tree.textV, Tree.fieldTexts, spaced]]
  iapply HΦ
  itrivial

/-- A pointer to it. -/
theorem sprintf_plus_ptr (l : Loc) (dq dqv : DFrac) (sl : GoSlice) (hl : l ≠ null) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.fmt ∗
        sl ↦*{dq} [interface.mkOk (go.PointerType sync.atomic.Value.ty) #l] ∗
        l ↦{dqv} sync.atomic.Value.mk interface.nil }}
      (App (App (Val (@! fmt.Sprintf)) (Val #(go!"%+v"))) (Val #sl))
    {{ RET #(go!"&{v:<nil>}"); True }} := by
  haveI : go.NotLayoutModelled go.any := ⟨rfl⟩
  have hT : NoMethodType (go.PointerType sync.atomic.Value.ty) := by
    refine ⟨by unfold SwitchType reflect.Value.ty; simp [go.bool, go.float32, go.float64, go.complex64,
      go.complex128, go.int, go.int8, go.int16, go.int32, go.int64, go.uint, go.uint8, go.uint16,
      go.uint32, go.uint64, go.uintptr, go.string], rfl, ?_, ?_, ?_⟩
    all_goals go_type_set
  obtain ⟨R, hR, h⟩ := holds_atomicValue (GF := GF) interface.nil .nil iprop(emp)
    (HoldsTree.nil (T := go.any) interface.nil rfl)
  have h' := HoldsTree.ptr _ l dqv _ R hT.2.2 hl h
  iintro %Φ ⟨#Hpkg, Hsl, Hl⟩ HΦ
  iapply (fmt.wp_Sprintf_tree true [] go!"%+v" (by simp) rfl _ _ _ sl dq hT
    (by rw [show _root_.Perennial.underlying (go.PointerType sync.atomic.Value.ty) =
      go.PointerType sync.atomic.Value.ty from go.is_underlying]; rfl)
    (by simp [Tree.At, Tree.AtFields, Tree.isComposite]) h') $$ [Hsl Hl]
  · iframe Hsl Hl
    isplitr
    · iexact Hpkg
    iapply hR.2
    itrivial
  inext
  iintro -
  rw [show [] ++ Tree.textV true (.ptr (.struct [(go!"v", .nil)])) = go!"&{v:<nil>}" by
    simp [Tree.textV, Tree.fieldTexts, spaced]]
  iapply HΦ
  itrivial

end

/-- info: 'Perennial.FmtSprintfTreeTest.sprintf_md' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sprintf_md

/-- info: 'Perennial.FmtSprintfTreeTest.sprintf_plus_struct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sprintf_plus_struct

/-- info: 'Perennial.FmtSprintfTreeTest.sprintf_plus_ptr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sprintf_plus_ptr

/-- info: 'Perennial.fmt.wp_Sprintf_tree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fmt.wp_Sprintf_tree

end FmtSprintfTreeTest

end Perennial
