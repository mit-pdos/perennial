/-
`reflect.Value.Index`'s spec.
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

/-- `v.Index(i)` of a `Value` of kind `Slice` (23), not read-only, of a slice type `S`
(underlying `[]E`) held indirectly in the variable `q` holding the slice `s`, and `i` in range:
the addressable `Value` of the element `&s[i]` (`reflElem`: flag `kE | flagIndir | flagAddr`). -/
abbrev reflect.Value.Index.spec : Prop :=
  ∀ {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V] {S E uE : go.GoType}
    [S ↓u go.SliceType E] [E ↓u uE] [go.NotLayoutModelled S] [go.NotLayoutModelled E]
    [IntoValTyped (GF := GF) V E] (kE : Nat) (v : Value) (q : Loc) (dq : DFrac) (s : GoSlice)
    (i : w64),
  go.kindOf uE = some kE →
  v.typ_' = go.tok S → v.ptr' = interface.mkOk (go.PointerType S) #q →
  v.flag' &&& W64 31 = W64 23 → v.flag' &&& W64 96 = W64 0 →
  0 ≤ sint.Z i → sint.Z i < sint.Z s.len →
    {{ isPkgInit (PROP := IProp GF) pkg_id.reflect ∗ q ↦{dq} s }}
      (App (Val (v @!! Value.ty @!! go!"Index")) (Val #i))
    {{ RET #(Value.mk (go.tok E) (interface.mkOk (go.PointerType E) #(sliceIndexRef V (sint.Z i) s))
        (W64 kE ||| W64 128 ||| W64 256)); q ↦{dq} s }}

end spec

end Perennial
