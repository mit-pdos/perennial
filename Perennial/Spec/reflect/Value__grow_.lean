/-
`reflect.Value.grow`'s spec.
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

/-- `v.grow(n)` of a `Value` of a slice type `S` (underlying `[]E`) held indirectly in the
variable `q` holding the slice `s` of elements `xs`, for `0 ≤ n` and `len(s)+n` not overflowing
(the model's panics "negative len" and "slice overflow" excluded): `*q` becomes a slice `s'` of
the same elements with room for `n` more, `s` itself when `len(s)+n ≤ cap(s)` and
`slices.Grow(s, n)` otherwise (`SliceGrow`); either way its capacity holds zero values past
`cap(s)` (`ownSliceCapZeroFrom`: none, when `s` had room), and `s`'s spare elements before.
(`grow` does not check `v`'s flag: `Grow` and `extendSlice` do.) -/
abbrev reflect.Value.grow.spec : Prop :=
  ∀ {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V] {S E : go.GoType}
    [S ↓u go.SliceType E] [go.NotLayoutModelled S] [IntoValTyped (GF := GF) V E]
    (v : Value) (q : Loc) (s : GoSlice) (xs : List V) (n : w64),
  v.typ_' = go.tok S → v.ptr' = interface.mkOk (go.PointerType S) #q →
  0 ≤ sint.Z n → sint.Z s.len + sint.Z n < 2 ^ 63 →
    {{ isPkgInit (PROP := IProp GF) pkg_id.reflect ∗ q ↦ s ∗ s ↦* xs ∗
        ownSliceCap V s (DFrac.own 1) }}
      (App (Val (v @!! Value.ty @!! go!"grow")) (Val #n))
    {{ (s' : GoSlice), RET #(); q ↦ s' ∗ s' ↦* xs ∗ ownSliceCapZeroFrom V s' s.cap (DFrac.own 1) ∗
        ⌜s'.len = s.len ∧ sint.Z s.len + sint.Z n ≤ sint.Z s'.cap⌝ }}

end spec

end Perennial
