/-
`reflect.Value.Elem`'s spec.
-/
module

public import Perennial.Proof.reflect.Base
public import Perennial.Proof.reflect.FlagRo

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

/-- `v.Elem()`, in four cases:
* a direct `Value` of kind `Pointer` (22) holding a pointer `l : *T`: the zero `Value` if `l` is
  nil, else the addressable `Value` of the `T` at `l` (`v`'s read-only bits, `flagIndir`,
  `flagAddr` and `T`'s kind), which holds `any(l)`;
* a `Value` of kind `Interface` (20) holding `any(q)` for a variable `q` of an interface type `T`
  (always indirect), whose value `y` is the interface `i`: `ValueOf(i)`, with the read-only bit
  `flagStickyRO` if `v` has a read-only bit (`flagRo`), so that a value under an unexported field
  stays read-only:
  * `i` is nil: the zero `Value`;
  * `i` holds a value `w` of type `t` that an interface stores in its data word
    (`directIfaceN n t = some true`): the direct `Value` holding `i`;
  * `i` holds a value `x : V` of another type `t`: the indirect `Value` holding `any(p)` for a new
    variable `p` holding `x`. -/
abbrev reflect.Value.Elem.spec : Prop :=
  (∀ (v : Value) (T : go.GoType) [go.NotLayoutModelled T] (k : Nat) (l : Loc),
  go.kindOf (_root_.Perennial.underlying T) = some k →
  v.typ_' = go.tok (go.PointerType T) → v.ptr' = interface.mkOk (go.PointerType T) #l →
  v.flag' &&& W64 31 = W64 22 → v.flag' &&& W64 128 = W64 0 →
    {{ isPkgInit (PROP := IProp GF) pkg_id.reflect }}
      (App (Val (v @!! Value.ty @!! go!"Elem")) (Val #()))
    {{ RET #(if l = null then (_root_.Perennial.zero_val reflect.Value) else
        Value.mk (go.tok T) (interface.mkOk (go.PointerType T) #l)
          (v.flag' &&& W64 96 ||| W64 128 ||| W64 256 ||| W64 k)); True }}) ∧
  (∀ (v : Value) {Y : Type} [ZeroVal Y] [TypedPointsto (GF := GF) Y] {T : go.GoType}
    {elems : List go.InterfaceElem} [T ↓u go.InterfaceType elems] [IntoValTyped (GF := GF) Y T]
    (q : Loc) (dq : DFrac) (y : Y),
  (#y : val) = #(interface.nil : GoInterface) →
  v.ptr' = interface.mkOk (go.PointerType T) #q → v.flag' &&& W64 31 = W64 20 →
    {{ isPkgInit (PROP := IProp GF) pkg_id.reflect ∗ q ↦{dq} y }}
      (App (Val (v @!! Value.ty @!! go!"Elem")) (Val #()))
    {{ RET #(_root_.Perennial.zero_val reflect.Value); q ↦{dq} y }}) ∧
  (∀ (v : Value) {Y : Type} [ZeroVal Y] [TypedPointsto (GF := GF) Y] {T : go.GoType}
    {elems : List go.InterfaceElem} [T ↓u go.InterfaceType elems] [IntoValTyped (GF := GF) Y T]
    {t u : go.GoType} [t ↓u u] (k n : Nat) (w : val) (q : Loc) (dq : DFrac) (y : Y),
  (#y : val) = #(interface.mkOk t w) → go.kindOf u = some k → reflect.directIfaceN n t = some true →
  v.ptr' = interface.mkOk (go.PointerType T) #q → v.flag' &&& W64 31 = W64 20 →
    {{ isPkgInit (PROP := IProp GF) pkg_id.reflect ∗ q ↦{dq} y }}
      (App (Val (v @!! Value.ty @!! go!"Elem")) (Val #()))
    {{ RET #(Value.mk (go.tok t) (interface.mkOk t w) (W64 k ||| flagRo v.flag')); q ↦{dq} y }}) ∧
  (∀ (v : Value) {Y : Type} [ZeroVal Y] [TypedPointsto (GF := GF) Y] {T : go.GoType}
    {elems : List go.InterfaceElem} [T ↓u go.InterfaceType elems] [IntoValTyped (GF := GF) Y T]
    {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V] {t u : go.GoType} [t ↓u u]
    [IntoValTyped (GF := GF) V t] (k n : Nat) (x : V) (q : Loc) (dq : DFrac) (y : Y),
  (#y : val) = #(interface.mkOk t #x) → go.kindOf u = some k →
  reflect.directIfaceN n t = some false → go.isInterfaceType u = false →
  v.ptr' = interface.mkOk (go.PointerType T) #q → v.flag' &&& W64 31 = W64 20 →
    {{ isPkgInit (PROP := IProp GF) pkg_id.reflect ∗ q ↦{dq} y }}
      (App (Val (v @!! Value.ty @!! go!"Elem")) (Val #()))
    {{ (p : Loc), RET #(Value.mk (go.tok t) (interface.mkOk (go.PointerType t) #p)
        (W64 k ||| W64 128 ||| flagRo v.flag')); q ↦{dq} y ∗ p ↦ x }})

end spec

end Perennial
