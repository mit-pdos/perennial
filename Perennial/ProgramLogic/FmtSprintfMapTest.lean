/-
`fmt.Sprintf("feature gates: %v", v)` for `v` an `atomic.Value` that holds a `map[F]bool`, `F` a
defined string type: `%v` of a struct with an unexported field that is an interface holding a map.
The outputs are those of go1.26.11:

    var v, e, z atomic.Value
    v.Store(map[F]bool{"b": false, "a": true})
    e.Store(map[F]bool{})
    fmt.Sprintf("feature gates: %v", v)  // feature gates: {map[a:true b:false]}
    fmt.Sprintf("feature gates: %v", e)  // feature gates: {map[]}
    fmt.Sprintf("feature gates: %v", z)  // feature gates: {<nil>}
-/
module

public import Perennial.Proof.fmt.Results

@[expose] public section

noncomputable section

namespace Perennial
namespace FmtSprintfMapTest

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open Perennial.fmt

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt reflectExt]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [fmt_sem : fmt.Assumptions] [atomic_sem : sync.atomic.Assumptions]

variable {F : go.GoType} [F ↓u go.string] [go.NotLayoutModelled F]

/-- `map[F]bool{"a": true, "b": false}`. -/
theorem sprintf_map (m : Loc) (dq dqm : DFrac) (sl : GoSlice) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.fmt ∗
        sl ↦*{dq} [interface.mkOk sync.atomic.Value.ty #(sync.atomic.Value.mk (stored F m))] ∗
        m ↦${dqm} (<[go!"b" := false]> (<[go!"a" := true]> (∅ : GMap GoString Bool))) }}
      (App (App (Val (@! fmt.Sprintf)) (Val #(go!"feature gates: %v"))) (Val #sl))
    {{ RET #(go!"feature gates: {map[a:true b:false]}");
        sl ↦*{dq} [interface.mkOk sync.atomic.Value.ty #(sync.atomic.Value.mk (stored F m))] ∗
        reflect.ownMapOrNil m dqm
          (<[go!"b" := false]> (<[go!"a" := true]> (∅ : GMap GoString Bool))) }} := by
  obtain ⟨R, hR, h⟩ := holds_stored (GF := GF) (F := F) m dqm
    (<[go!"b" := false]> (<[go!"a" := true]> (∅ : GMap GoString Bool)))
    [(go!"a", true), (go!"b", false)]
    (by
      rw [GMap.map_size_insert_None _ _ _ (by
          rw [GMap.lookup_insert_ne _ _ (by decide)]; exact GMap.lookup_empty _),
        GMap.map_size_insert_None _ _ _ (GMap.lookup_empty _), GMap.map_size_empty]
      decide)
    (by
      intro k v
      rw [GMap.lookup_insert_Some, GMap.lookup_insert_Some, GMap.lookup_empty]
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil]
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h)
        · exact Or.inr ⟨by decide, Or.inl ⟨rfl, rfl⟩⟩
        · exact Or.inl ⟨rfl, rfl⟩
        · exact h.elim
      · rintro (⟨rfl, rfl⟩ | ⟨-, ⟨rfl, rfl⟩ | ⟨-, h⟩⟩)
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · exact Or.inl ⟨rfl, rfl⟩
        · cases h)
    (by
      refine List.pairwise_cons.2 ⟨fun b hb => ?_, List.pairwise_singleton _ _⟩
      obtain rfl := List.mem_singleton.1 hb
      exact List.Lex.rel (by decide))
  iintro %Φ ⟨#Hpkg, Hsl, Hm⟩ HΦ
  iapply (fmt.wp_Sprintf_atomicValue go!"feature gates: " _ (by decide) (by decide) _ _ R sl dq h) $$ [Hsl Hm]
  · iframe Hsl
    isplitr
    · iexact Hpkg
    iapply hR.2
    unfold reflect.ownMapOrNil
    ileft
    iexact Hm
  inext
  iintro ⟨Hsl, HR⟩
  rw [show go!"feature gates: " ++ (Tree.struct [(go!"v", .iface (.map ([(go!"a", true), (go!"b", false)].map
    fun e => (.str e.1, .bool e.2))))]).text = go!"feature gates: {map[a:true b:false]}" by
      simp [Tree.textV, Tree.fieldTexts, Tree.entryTexts, spaced]]
  iapply HΦ
  iframe Hsl
  iapply hR.1 $$ HR

/-- An empty map, or a nil one. -/
theorem sprintf_empty (m : Loc) (dq dqm : DFrac) (sl : GoSlice) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.fmt ∗
        sl ↦*{dq} [interface.mkOk sync.atomic.Value.ty #(sync.atomic.Value.mk (stored F m))] ∗
        reflect.ownMapOrNil m dqm (∅ : GMap GoString Bool) }}
      (App (App (Val (@! fmt.Sprintf)) (Val #(go!"feature gates: %v"))) (Val #sl))
    {{ RET #(go!"feature gates: {map[]}");
        sl ↦*{dq} [interface.mkOk sync.atomic.Value.ty #(sync.atomic.Value.mk (stored F m))] ∗
        reflect.ownMapOrNil m dqm (∅ : GMap GoString Bool) }} := by
  obtain ⟨R, hR, h⟩ := holds_stored (GF := GF) (F := F) m dqm ∅ []
    (by rw [GMap.map_size_empty]; decide) (by intro k v; rw [GMap.lookup_empty]; simp) .nil
  iintro %Φ ⟨#Hpkg, Hsl, Hm⟩ HΦ
  iapply (fmt.wp_Sprintf_atomicValue go!"feature gates: " _ (by decide) (by decide) _ _ R sl dq h) $$ [Hsl Hm]
  · iframe Hsl
    isplitr
    · iexact Hpkg
    iapply hR.2 $$ Hm
  inext
  iintro ⟨Hsl, HR⟩
  rw [show go!"feature gates: " ++ (Tree.struct [(go!"v", .iface (.map (([] : List (GoString × Bool)).map
    fun e => (.str e.1, .bool e.2))))]).text = go!"feature gates: {map[]}" by
      simp [Tree.textV, Tree.fieldTexts, Tree.entryTexts, spaced]]
  iapply HΦ
  iframe Hsl
  iapply hR.1 $$ HR

/-- An `atomic.Value` in which nothing was stored. -/
theorem sprintf_nil (dq : DFrac) (sl : GoSlice) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.fmt ∗
        sl ↦*{dq} [interface.mkOk sync.atomic.Value.ty #(sync.atomic.Value.mk interface.nil)] }}
      (App (App (Val (@! fmt.Sprintf)) (Val #(go!"feature gates: %v"))) (Val #sl))
    {{ RET #(go!"feature gates: {<nil>}");
        sl ↦*{dq} [interface.mkOk sync.atomic.Value.ty #(sync.atomic.Value.mk interface.nil)] }} := by
  haveI : go.NotLayoutModelled go.any := ⟨rfl⟩
  have h : HoldsTree (GF := GF) (W64 32) go.any ⟨GoInterface, interface.nil⟩ .nil iprop(emp) :=
    HoldsTree.nil (T := go.any) interface.nil rfl
  iintro %Φ ⟨#Hpkg, Hsl⟩ HΦ
  iapply (fmt.wp_Sprintf_atomicValue go!"feature gates: " _ (by decide) (by decide) _ _ _ sl dq h) $$ [Hsl]
  · iframe Hsl
    iexact Hpkg
  inext
  iintro ⟨Hsl, -⟩
  rw [show go!"feature gates: " ++ (Tree.struct [(go!"v", Tree.nil)]).text = go!"feature gates: {<nil>}" by
    simp [Tree.textV, Tree.fieldTexts, spaced]]
  iapply HΦ
  iexact Hsl

end

/-- info: 'Perennial.FmtSprintfMapTest.sprintf_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sprintf_map

/-- info: 'Perennial.FmtSprintfMapTest.sprintf_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sprintf_empty

/-- info: 'Perennial.FmtSprintfMapTest.sprintf_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sprintf_nil

/-- info: 'Perennial.fmt.wp_Sprintf_atomicValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fmt.wp_Sprintf_atomicValue

/-- info: 'Perennial.fmt.holds_stored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fmt.holds_stored

/-- info: 'Perennial.fmt.pp.wp_printValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fmt.pp.wp_printValue

/-- info: 'Perennial.fmt.wp_Sprintf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fmt.wp_Sprintf

/-- info: 'Perennial.fmt.exists_sorted_entries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fmt.exists_sorted_entries

end FmtSprintfMapTest

end Perennial
