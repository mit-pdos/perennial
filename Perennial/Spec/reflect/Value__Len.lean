/-
`reflect.Value.Len`'s spec.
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

/-- `v.Len()`:
* of a `Value` of kind `Slice` (23) of a slice type `S` (underlying `[]E`) held indirectly, in the
  variable `q` holding the slice `s` (as `Elem()`, `Index` and an indirect `ValueOf` hold it):
  `len(s)`. (`slicePtr`: `v`'s pointer converted to `*[]E`.)
* of a `Value` holding a map `m` (possibly nil) of type `M`, of underlying type `map[Kt]Vt`, with
  the entries `E`: the number of entries, which is below `2^63` (`wp_map_len_lt`). -/
abbrev reflect.Value.Len.spec : Prop :=
  (∀ {S E : go.GoType} [S ↓u go.SliceType E] [go.NotLayoutModelled S] (v : Value) (q : Loc)
    (dq : DFrac) (s : GoSlice),
  v.typ_' = go.tok S → v.ptr' = interface.mkOk (go.PointerType S) #q →
  v.flag' &&& W64 31 = W64 23 →
    {{ isPkgInit (PROP := IProp GF) pkg_id.reflect ∗ q ↦{dq} s }}
      (App (Val (v @!! Value.ty @!! go!"Len")) (Val #()))
    {{ RET #s.len; q ↦{dq} s }}) ∧
  (∀ {K V : Type} [ZeroVal K] [DecidableEq K] [MapKeys K] [ZeroVal V] [go.IntoValInj K]
    {M Kt Vt : go.GoType} [M ↓u go.MapType Kt Vt] [go.NotLayoutModelled M] (v : Value) (m : Loc)
    (dq dqm : DFrac) (E : GMap K V),
    {{ isPkgInit (PROP := IProp GF) pkg_id.reflect ∗ v.holds M dq m ∗
        reflect.ownMapOrNil m dqm E }}
      (App (Val (v @!! Value.ty @!! go!"Len")) (Val #()))
    {{ RET #(W64 (GMap.size E)); v.holds M dq m ∗ reflect.ownMapOrNil m dqm E ∗
        ⌜GMap.size E < 2 ^ 63⌝ }})

end spec

end Perennial
