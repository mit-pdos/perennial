/-
Results of `internal/fmtsort` derived from the linked ones: `Sort` of a map whose keys are strings,
in the order that `compare` gives them.
-/
module

public import Perennial.Proof.internal.fmtsort.Link

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace internal.fmtsort

section results
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt reflectExt]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : internal.fmtsort.Assumptions]

/-- `Sort` of a map with keys of a type of underlying type `string` (`wp_Sort` and `wp_compare`):
the entries in the order of their keys, bytewise. -/
theorem wp_Sort_string {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V] {M Kt Vt : go.GoType}
    [M ↓u go.MapType Kt Vt] [Kt ↓u go.string] [go.NotLayoutModelled M] [go.NotLayoutModelled Kt]
    [go.NotLayoutModelled Vt] [IntoValTyped (GF := GF) GoString Kt] [IntoValTyped (GF := GF) V Vt]
    (kv nv : Nat) (dv : Bool) (mapValue : reflect.Value) (m : Loc) (dq dqm : DFrac)
    (E : GMap GoString V) (hkv : go.kindOf (_root_.Perennial.underlying Vt) = some kv)
    (hdv : reflect.directIfaceN nv Vt = some dv) (hsize : GMap.size E ≤ 2 ^ 62) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.internal.fmtsort ∗ mapValue.holds M dq m ∗
        reflect.ownMapOrNil m dqm E }}
      (App (Val (@! «Sort»)) (Val #mapValue))
    {{ (sl : GoSlice) (es : List (reflect.MapEntry GoString V reflect.Value)), RET #sl;
        mapValue.holds M dq m ∗ reflect.ownMapOrNil m dqm E ∗ ⌜reflect.isEntries es E⌝ ∗
        ⌜∀ (i j : Nat) ei ej, es[i]? = some ei → es[j]? = some ej → i < j →
          ¬ go.GoStringLt ej.key ei.key⌝ ∗
        sl ↦* es.map (fun e => KeyValue.mk e.keyH e.elemH) ∗
        [∗list] e ∈ es,
          reflect.ownMapEntry Kt Vt mapValue.flag' DFrac.discard (DFrac.own 1) e }} := by
  have hk : go.kindOf go.string = some 24 := by
    simp [go.kindOf, List.find?, go.bool, go.int, go.int8, go.int16, go.int32, go.int64, go.uint,
      go.uint8, go.uint16, go.uint32, go.uint64, go.uintptr, go.float32, go.float64,
      go.complex64, go.complex128, go.string]
  exact internal.fmtsort.wp_Sort (GF := GF) (hG := hG) (Kt := Kt) (Vt := Vt) go.GoStringLt
    slices.StrictWeakOrder_goStringLt 24 kv 1 nv false dv mapValue m dq dqm E
    (internal.fmtsort.wp_compare.1 (T := Kt)) (by rw [go.is_underlying (t := Kt)]; exact hk) hkv
    (reflect.directIfaceN_of_kind (u := go.string) 0 hk (by decide) (by decide)) hdv hsize

end results

end internal.fmtsort

end Perennial
