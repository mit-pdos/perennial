/-
`reflect.Value.Interface`'s spec.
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

/-- `v.Interface()` of a `Value` that is not read-only, in four cases (the first two of kind
`Pointer` (22) and not a method value):
* a direct `Value` holding `any(l)` for `l : *T`: `any(l)`;
* an indirect `Value` (`flagIndir`) of a pointer type `P` holding `any(q)` for a variable `q : *P`
  holding `l` (the addressable `Value` that `Elem()` of a `Value` of a `**T` and `Index(i)` of a
  `Value` of a `[]*T` return): `any(l)` at `P`;
* a `Value` that holds a value `x` of a type `T` that is not an interface type, whose `directIfaceN`
  is defined: `any(x)` at `T`;
* a `Value` of kind `Interface` (20) holding `any(q)` for a variable `q` of an interface type
  (always indirect), whose value is the interface `i`: `i`. -/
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
    {{ RET #(interface.mkOk P #l); q ↦{dq} l }}) ∧
  (∀ (v : Value) {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V] {T u : go.GoType} [T ↓u u]
    [IntoValTyped (GF := GF) V T] (n : Nat) (d : Bool) (dq : DFrac) (x : V),
  go.isInterfaceType u = false → reflect.directIfaceN n T = some d → v.flag' &&& W64 96 = W64 0 →
    {{ isPkgInit (PROP := IProp GF) pkg_id.reflect ∗ v.holds T dq x }}
      (App (Val (v @!! Value.ty @!! go!"Interface")) (Val #()))
    {{ RET #(interface.mkOk T #x); v.holds T dq x }}) ∧
  (∀ (v : Value) {Y : Type} [ZeroVal Y] [TypedPointsto (GF := GF) Y] {T : go.GoType}
    {elems : List go.InterfaceElem} [T ↓u go.InterfaceType elems] [IntoValTyped (GF := GF) Y T]
    (q : Loc) (dq : DFrac) (y : Y) (i : GoInterface),
  (#y : val) = #i → v.ptr' = interface.mkOk (go.PointerType T) #q → v.flag' &&& W64 31 = W64 20 →
  v.flag' &&& W64 608 = W64 0 →
    {{ isPkgInit (PROP := IProp GF) pkg_id.reflect ∗ q ↦{dq} y }}
      (App (Val (v @!! Value.ty @!! go!"Interface")) (Val #()))
    {{ RET #i; q ↦{dq} y }})

end spec

end Perennial
