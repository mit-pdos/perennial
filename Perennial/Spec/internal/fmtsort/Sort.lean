/-
`internal.fmtsort.Sort`'s spec.
-/
module

public import Perennial.Proof.internal.fmtsort.Order
public import Perennial.Proof.slices.SortBasics

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : internal.fmtsort.Assumptions]

/-- `Sort(mapValue)` of a `Value` holding a map `m` (possibly nil) of type `M`, of underlying type
`map[Kt]Vt`, with the entries `E`, when `compare` orders the keys by the strict weak order `lt`
(`comparesKeys`, which `compare.spec` gives for strings, booleans and integers): a new slice of the
`KeyValue`s of the entries, each entry of `E` once (`isEntries`), in the order of their keys. The
`Value`s hold copies, read-only if `mapValue` is (`ownMapEntry`); what holds a key is read-only for
good (`□`), as `compare` reads it in the comparisons of the sort. The map is only read. -/
abbrev internal.fmtsort.Sort.spec : Prop :=
  ∀ {K V : Type} [ZeroVal K] [DecidableEq K] [MapKeys K] [ZeroVal V] [go.IntoValInj K]
    [TypedPointsto (GF := GF) K] [TypedPointsto (GF := GF) V] {M Kt Vt : go.GoType}
    [M ↓u go.MapType Kt Vt] [go.NotLayoutModelled M] [go.NotLayoutModelled Kt]
    [go.NotLayoutModelled Vt] [IntoValTyped (GF := GF) K Kt] [IntoValTyped (GF := GF) V Vt]
    (lt : K → K → Prop) (_SWO : slices.StrictWeakOrder lt)
    (kk kv nk nv : Nat) (dk dv : Bool) (mapValue : reflect.Value) (m : Loc) (dq dqm : DFrac)
    (E : GMap K V),
  internal.fmtsort.comparesKeys GF Kt lt →
  go.kindOf (_root_.Perennial.underlying Kt) = some kk →
  go.kindOf (_root_.Perennial.underlying Vt) = some kv →
  reflect.directIfaceN nk Kt = some dk → reflect.directIfaceN nv Vt = some dv →
  GMap.size E ≤ 2 ^ 62 →
    {{ isPkgInit (PROP := IProp GF) pkg_id.internal.fmtsort ∗ mapValue.holds M dq m ∗
        reflect.ownMapOrNil m dqm E }}
      (App (Val (@! «Sort»)) (Val #mapValue))
    {{ (sl : GoSlice) (es : List (reflect.MapEntry K V reflect.Value)), RET #sl;
        mapValue.holds M dq m ∗ reflect.ownMapOrNil m dqm E ∗ ⌜reflect.isEntries es E⌝ ∗
        ⌜∀ (i j : Nat) ei ej, es[i]? = some ei → es[j]? = some ej → i < j → ¬ lt ej.key ei.key⌝ ∗
        sl ↦* es.map (fun e => KeyValue.mk e.keyH e.elemH) ∗
        [∗list] e ∈ es,
          reflect.ownMapEntry Kt Vt mapValue.flag' DFrac.discard (DFrac.own 1) e }}

end spec

end Perennial
