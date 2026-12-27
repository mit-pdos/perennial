/-
The specs of `reflect.Value.Field`, `Value.NumField`, `Value.Len` of a map and
`reflect.MapEntries`, used at concrete types: `atomic.Value`, a struct with one unexported field,
and a defined map type `map[K]bool` with `K` a defined string type.
-/
module

public import Perennial.Proof.reflect.Link
public import Perennial.Proof.sync.atomic.Base
public import Perennial.Spec.internal.fmtsort.compare

@[expose] public section

noncomputable section

namespace Perennial
namespace ReflectFieldMapTest

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

example : go.exportedName go!"Addr" = some true := by decide
example : go.exportedName go!"v" = some false := by decide
example : go.exportedName go!"_x" = some false := by decide
/-- `É`, an upper-case letter that is not ASCII: not modelled. -/
example : go.exportedName go!"É" = none := by decide

theorem hk : (W64 25 ||| W64 128) &&& W64 31 = W64 25 := by decide
theorem hi : (W64 25 ||| W64 128) &&& W64 128 ≠ W64 0 := by decide

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt reflectExt]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [reflect_sem : reflect.Assumptions]

/-- `ValueOf(a).NumField()` for `a` an `atomic.Value`: 1. -/
theorem atomicValue_NumField [atomic_sem : sync.atomic.Assumptions] (q : Loc) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.reflect }}
      (App (Val (reflect.Value.mk (go.tok sync.atomic.Value.ty)
        (interface.mkOk (go.PointerType sync.atomic.Value.ty) #q) (W64 25 ||| W64 128)
        @!! reflect.Value.ty @!! go!"NumField")) (Val #()))
    {{ RET #(W64 1); True }} := by
  haveI : go.NotLayoutModelled sync.atomic.Value.ty := ⟨by unfold sync.atomic.Value.ty; decide⟩
  have h := reflect.Value.wp_NumField (GF := GF) (hG := hG) (S := sync.atomic.Value.ty)
    (fs := sync.atomic.Value.fields) (reflect.Value.mk (go.tok sync.atomic.Value.ty)
        (interface.mkOk (go.PointerType sync.atomic.Value.ty) #q) (W64 25 ||| W64 128)) rfl hk
  rw [show (sync.atomic.Value.fields.length : Int) = 1 by unfold sync.atomic.Value.fields; rfl] at h
  exact h

/-- `ValueOf(a).Field(0)` for `a` an `atomic.Value` in the variable `q`: the `Value` of its field
`v`, of type `any`, at `&q.v`, with the flag `Interface | flagIndir | flagStickyRO`. -/
theorem atomicValue_Field [atomic_sem : sync.atomic.Assumptions] (q : Loc) (hq : q ≠ null) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.reflect }}
      (App (Val (reflect.Value.mk (go.tok sync.atomic.Value.ty)
        (interface.mkOk (go.PointerType sync.atomic.Value.ty) #q) (W64 25 ||| W64 128)
        @!! reflect.Value.ty @!! go!"Field")) (Val #(W64 0)))
    {{ RET #(reflect.Value.mk (go.tok go.any) (interface.mkOk (go.PointerType go.any)
        #(structFieldRef sync.atomic.Value go!"v" q)) (W64 20 ||| W64 128 ||| W64 32)); True }} := by
  haveI : go.NotLayoutModelled sync.atomic.Value.ty := ⟨by unfold sync.atomic.Value.ty; decide⟩
  haveI : go.NotLayoutModelled (go.fieldDeclType (go.field_decl.FieldDecl go!"v" go.any)) := ⟨rfl⟩
  have hu : underlying go.any = go.any := go.is_underlying
  have h := reflect.Value.wp_Field (GF := GF) (hG := hG) (S := sync.atomic.Value.ty)
    (fs := sync.atomic.Value.fields) (V := sync.atomic.Value)
    (go.field_decl.FieldDecl go!"v" go.any) 20 false (reflect.Value.mk (go.tok sync.atomic.Value.ty)
        (interface.mkOk (go.PointerType sync.atomic.Value.ty) #q) (W64 25 ||| W64 128)) q (W64 0)
    rfl rfl hk hi hq (by unfold sync.atomic.Value.fields; show 1 < 2 ^ 63; decide) (by decide)
    (by unfold sync.atomic.Value.fields; rfl) (by decide) (by decide) (by unfold sync.atomic.Value.ty; decide)
    (by rw [show go.fieldDeclType (go.field_decl.FieldDecl go!"v" go.any) = go.any from rfl, hu]; rfl)
  rw [show reflect.fieldFlag (W64 25 ||| W64 128) (go.field_decl.FieldDecl go!"v" go.any) false 20 =
    W64 20 ||| W64 128 ||| W64 32 by decide] at h
  exact h

/-- `MapEntries` of a `Value` of a defined map type `M` with keys of a defined string type `S`:
`map[S]bool`. -/
theorem stringMap_MapEntries {M S : go.GoType} [M ↓u go.MapType S go.bool] [S ↓u go.string]
    [go.NotLayoutModelled M] [go.NotLayoutModelled S] [IntoValTyped (GF := GF) GoString S]
    (v : reflect.Value) (m : Loc) (dq dqm : DFrac) (E : GMap GoString Bool) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.reflect ∗ v.holds M dq m ∗ reflect.ownMapOrNil m dqm E }}
      (App (Val (@! reflect.MapEntries)) (Val #v))
    {{ (ks vs : GoSlice) (es : List (reflect.MapEntry GoString Bool reflect.Value)),
        RET (PairV #ks #vs);
        v.holds M dq m ∗ reflect.ownMapOrNil m dqm E ∗ ⌜reflect.isEntries es E⌝ ∗
        ks ↦* es.map (·.keyH) ∗ vs ↦* es.map (·.elemH) ∗
        [∗list] e ∈ es, reflect.ownMapEntry S go.bool v.flag' (DFrac.own 1) (DFrac.own 1) e }} := by
  haveI : go.NotLayoutModelled go.bool := ⟨by decide⟩
  have hks : go.kindOf go.string = some 24 := by
    simp [go.kindOf, List.find?, go.bool, go.int, go.int8, go.int16, go.int32, go.int64, go.uint,
      go.uint8, go.uint16, go.uint32, go.uint64, go.uintptr, go.float32, go.float64,
      go.complex64, go.complex128, go.string]
  have hkb : go.kindOf go.bool = some 1 := by simp [go.kindOf, List.find?, go.bool]
  exact reflect.wp_MapEntries (GF := GF) (hG := hG) 24 1 1 1 false false v m dq dqm E
    (by rw [go.is_underlying (t := S)]; exact hks)
    (by rw [go.is_underlying (t := go.bool)]; exact hkb)
    (reflect.directIfaceN_of_kind (u := go.string) 0 hks (by decide) (by decide))
    (reflect.directIfaceN_of_kind (u := go.bool) 0 hkb (by decide) (by decide))

/-- `compare.spec` at `int`. -/
theorem compare_int [fmtsort_sem : internal.fmtsort.Assumptions]
    (h : internal.fmtsort.compare.spec (GF := GF) (hG := hG)) :
    internal.fmtsort.comparesKeys GF go.int (fun x y : w64 => sint.Z x < sint.Z y) := by
  haveI : go.NotLayoutModelled go.int := ⟨by decide⟩
  exact h.2.2.1 (T := go.int) (u := go.int) 2 (fun x => x)
    (by simp [go.kindOf, List.find?, go.bool, go.int]) (by decide) (by decide)

end

/-- info: 'Perennial.ReflectFieldMapTest.atomicValue_NumField' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms atomicValue_NumField

/-- info: 'Perennial.ReflectFieldMapTest.atomicValue_Field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms atomicValue_Field

/-- info: 'Perennial.ReflectFieldMapTest.stringMap_MapEntries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms stringMap_MapEntries

/-- info: 'Perennial.reflect.Value.wp_Len' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reflect.Value.wp_Len

end ReflectFieldMapTest

end Perennial
