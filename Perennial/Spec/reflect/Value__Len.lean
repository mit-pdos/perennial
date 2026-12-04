/-
`reflect.Value.Len`'s spec.
-/
module

public import Perennial.Proof.reflect.Base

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

/-- `v.Len()` of a `Value` of kind `Slice` (23) of a slice type `S` (underlying `[]E`) held
indirectly, in the variable `q` holding the slice `s` (as `Elem()`, `Index` and an indirect
`ValueOf` hold it): `len(s)`. (`slicePtr`: `v`'s pointer converted to `*[]E`.) -/
abbrev reflect.Value.Len.spec : Prop :=
  ∀ {S E : go.GoType} [S ↓u go.SliceType E] [go.NotLayoutModelled S] (v : Value) (q : Loc)
    (dq : DFrac) (s : GoSlice),
  v.typ_' = go.tok S → v.ptr' = interface.mkOk (go.PointerType S) #q →
  v.flag' &&& W64 31 = W64 23 →
    {{ isPkgInit (PROP := IProp GF) pkg_id.reflect ∗ q ↦{dq} s }}
      (App (Val (v @!! Value.ty @!! go!"Len")) (Val #()))
    {{ RET #s.len; q ↦{dq} s }}

end spec

end Perennial
