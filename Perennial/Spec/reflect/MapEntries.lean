/-
`reflect.MapEntries`'s spec (an addition of the model, for `internal/fmtsort.Sort`).
-/
module

public import Perennial.Proof.reflect.Holds

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : reflect.Assumptions]

/-- `MapEntries(v)` of a `Value` holding a map `m` (possibly nil) of type `M`, of underlying type
`map[Kt]Vt`, with the entries `E`: the `Value`s of the keys and of the elements, entry by entry,
each entry of `E` once, in some order (`isEntries`). They hold copies, read-only if `v` is
(`ownMapEntry`). The map is only read, and given back. -/
abbrev reflect.MapEntries.spec : Prop :=
  ∀ {K V : Type} [ZeroVal K] [DecidableEq K] [MapKeys K] [ZeroVal V] [go.IntoValInj K]
    [TypedPointsto (GF := GF) K] [TypedPointsto (GF := GF) V] {M Kt Vt : go.GoType}
    [M ↓u go.MapType Kt Vt] [go.NotLayoutModelled M] [go.NotLayoutModelled Kt]
    [go.NotLayoutModelled Vt] [IntoValTyped (GF := GF) K Kt] [IntoValTyped (GF := GF) V Vt]
    (kk kv nk nv : Nat) (dk dv : Bool) (v : Value) (m : Loc) (dq dqm : DFrac) (E : GMap K V),
  go.kindOf (_root_.Perennial.underlying Kt) = some kk →
  go.kindOf (_root_.Perennial.underlying Vt) = some kv →
  reflect.directIfaceN nk Kt = some dk → reflect.directIfaceN nv Vt = some dv →
    {{ isPkgInit (PROP := IProp GF) pkg_id.reflect ∗ v.holds M dq m ∗
        reflect.ownMapOrNil m dqm E }}
      (App (Val (@! MapEntries)) (Val #v))
    {{ (ks vs : GoSlice) (es : List (reflect.MapEntry K V Value)), RET (PairV #ks #vs);
        v.holds M dq m ∗ reflect.ownMapOrNil m dqm E ∗ ⌜reflect.isEntries es E⌝ ∗
        ks ↦* es.map (·.keyH) ∗ vs ↦* es.map (·.elemH) ∗
        [∗list] e ∈ es, reflect.ownMapEntry Kt Vt v.flag' (DFrac.own 1) (DFrac.own 1) e }}

end spec

end Perennial
