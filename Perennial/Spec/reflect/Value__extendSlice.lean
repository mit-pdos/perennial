/-
`reflect.Value.extendSlice`'s spec.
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

/-- `v.extendSlice(n)` of a `Value` of kind `Slice` (23), not read-only, of a slice type `S`
(underlying `[]E`), held indirectly in the variable `q` holding the slice `s` of elements `xs`, for
`0 ≤ n` and `len(s)+n` not overflowing: the `Value` (flag `Slice | flagIndir`, as `MakeSlice`'s) of
a new variable `q'` holding a slice of `xs` and `n` more elements `ys`, whatever the capacity held.
`q` still holds `s`, but `s`'s elements and capacity are given up: the new slice may be in place. -/
abbrev reflect.Value.extendSlice.spec : Prop :=
  ∀ {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V] {S E : go.GoType}
    [S ↓u go.SliceType E] [go.NotLayoutModelled S] [IntoValTyped (GF := GF) V E]
    (v : Value) (q : Loc) (dq : DFrac) (s : GoSlice) (xs : List V) (n : w64),
  v.typ_' = go.tok S → v.ptr' = interface.mkOk (go.PointerType S) #q →
  v.flag' &&& W64 31 = W64 23 → v.flag' &&& W64 96 = W64 0 →
  0 ≤ sint.Z n → sint.Z s.len + sint.Z n < 2 ^ 63 →
    {{ isPkgInit (PROP := IProp GF) pkg_id.reflect ∗ q ↦{dq} s ∗ s ↦* xs ∗
        ownSliceCap V s (DFrac.own 1) }}
      (App (Val (v @!! Value.ty @!! go!"extendSlice")) (Val #n))
    {{ (q' : Loc) (s' : GoSlice) (ys : List V),
        RET #(Value.mk (go.tok S) (interface.mkOk (go.PointerType S) #q') (W64 23 ||| W64 128));
        q ↦{dq} s ∗ q' ↦ s' ∗ s' ↦* (xs ++ ys) ∗ ownSliceCap V s' (DFrac.own 1) ∗
        ⌜ys.length = sint.nat n⌝ }}

end spec

end Perennial
