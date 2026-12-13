/-
`reflect.Value.Interface`'s spec.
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

/-- `v.Interface()` of a `Value` of kind `Pointer` (22), not read-only and not a method value, in
two cases:
* a direct `Value` holding `any(l)` for `l : *T`: `any(l)`;
* an indirect `Value` (`flagIndir`) of a pointer type `P` holding `any(q)` for a variable `q : *P`
  holding `l` (the addressable `Value` that `Elem()` of a `Value` of a `**T` and `Index(i)` of a
  `Value` of a `[]*T` return): `any(l)` at `P`. -/
abbrev reflect.Value.Interface.spec : Prop :=
  (∀ (v : Value) (T : go.GoType) (l : Loc),
  v.typ_' = go.tok (go.PointerType T) → v.ptr' = interface.mkOk (go.PointerType T) #l →
  v.flag' &&& W64 31 = W64 22 → v.flag' &&& W64 736 = W64 0 →
    {{ isPkgInit (PROP := IProp GF) pkg_id.reflect }}
      (App (Val (v @!! Value.ty @!! go!"Interface")) (Val #()))
    {{ RET #(interface.mkOk (go.PointerType T) #l); True }}) ∧
  (∀ (v : Value) {P E : go.GoType} [P ↓u go.PointerType E] [go.NotLayoutModelled P] (q : Loc)
    (dq : DFrac) (l : Loc),
  v.typ_' = go.tok P → v.ptr' = interface.mkOk (go.PointerType P) #q →
  v.flag' &&& W64 31 = W64 22 → v.flag' &&& W64 608 = W64 0 → v.flag' &&& W64 128 ≠ W64 0 →
    {{ isPkgInit (PROP := IProp GF) pkg_id.reflect ∗ q ↦{dq} l }}
      (App (Val (v @!! Value.ty @!! go!"Interface")) (Val #()))
    {{ RET #(interface.mkOk P #l); q ↦{dq} l }})

end spec

end Perennial
