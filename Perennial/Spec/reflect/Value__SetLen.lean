/-
`reflect.Value.SetLen`'s spec.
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

/-- `v.SetLen(n)` of an addressable, not read-only `Value` of kind `Slice` (23) of a slice type
`S` (underlying `[]E`), the variable `q` holding the slice `s`, and `0 ≤ n ≤ cap(s)`:
`*q = s[:n]`. -/
abbrev reflect.Value.SetLen.spec : Prop :=
  ∀ {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V] {S E : go.GoType}
    [S ↓u go.SliceType E] [go.NotLayoutModelled S] [IntoValTyped (GF := GF) V E]
    (v : Value) (q : Loc) (s : GoSlice) (n : w64),
  v.typ_' = go.tok S → v.ptr' = interface.mkOk (go.PointerType S) #q →
  v.flag' = W64 23 ||| W64 128 ||| W64 256 →
  0 ≤ sint.Z n → sint.Z n ≤ sint.Z s.cap →
    {{ isPkgInit (PROP := IProp GF) pkg_id.reflect ∗ q ↦ s }}
      (App (Val (v @!! Value.ty @!! go!"SetLen")) (Val #n))
    {{ RET #(); q ↦ slice.slice s V (W64 0) n }}

end spec

end Perennial
