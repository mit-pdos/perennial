/-
`reflect.Value.IsNil`'s spec.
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

/-- `v.IsNil()`, in five cases:
* a direct `Value` of kind `Pointer` (22) holding a pointer `l` (not a method value): whether
  `l` is nil;
* a `Value` of kind `Slice` (23) holding `any(q)` for a variable `q` of slice type: whether the
  slice `*q` is nil;
* a `Value` of any other kind than `Chan`, `Func`, `Interface`, `Map`, `Pointer`, `Slice`,
  `UnsafePointer` (the zero `Value`, of kind 0, included): Go's panic
  `&ValueError{"reflect.Value.IsNil", k}` for the kind `k`;
* an indirect `Value` (`flagIndir`) of kind `Pointer`, not a method value, holding `any(q)` for a
  variable `q` of pointer type (the addressable `Value` that `Elem()` of a `Value` of a `**T` and
  `Index(i)` of a `Value` of a `[]*T` return): whether the pointer `*q` is nil;
* a `Value` of kind `Interface` (20) holding `any(q)` for a variable `q` of an interface type
  (always indirect), whose value is the interface `i`: whether `i` is nil. -/
abbrev reflect.Value.IsNil.spec : Prop :=
  (∀ (v : Value) {t e : go.GoType} [t ↓u go.PointerType e] [go.NotLayoutModelled t] (l : Loc),
  v.flag' &&& W64 31 = W64 22 → v.flag' &&& W64 640 = W64 0 →
  v.ptr' = interface.mkOk t #l →
    {{ isPkgInit (PROP := IProp GF) pkg_id.reflect }}
      (App (Val (v @!! Value.ty @!! go!"IsNil")) (Val #()))
    {{ RET #(decide (l = null)); True }}) ∧
  (∀ (v : Value) {t e : go.GoType} [t ↓u go.SliceType e] [go.NotLayoutModelled t] (q : Loc)
    (dq : DFrac) (s : GoSlice),
  v.flag' &&& W64 31 = W64 23 → v.ptr' = interface.mkOk (go.PointerType t) #q →
    {{ isPkgInit (PROP := IProp GF) pkg_id.reflect ∗ q ↦{dq} s }}
      (App (Val (v @!! Value.ty @!! go!"IsNil")) (Val #()))
    {{ RET #(decide (s = slice.nil)); q ↦{dq} s }}) ∧
  (∀ (v : Value) (Φ : val → IProp GF),
  v.flag' &&& W64 31 ∉ [W64 18, W64 19, W64 20, W64 21, W64 22, W64 23, W64 26] →
    isPkgInit (PROP := IProp GF) pkg_id.reflect ∗
      (∀ l : Loc, l ↦ ValueError.mk go!"reflect.Value.IsNil" (v.flag' &&& W64 31) -∗
        Φ (PanicV #(interface.mkOk (go.PointerType ValueError.ty) #l))) ⊢
      WP (App (Val (v @!! Value.ty @!! go!"IsNil")) (Val #())) {{ Φ }}) ∧
  (∀ (v : Value) {t e : go.GoType} [t ↓u go.PointerType e] [go.NotLayoutModelled t] (q : Loc)
    (dq : DFrac) (l : Loc),
  v.flag' &&& W64 31 = W64 22 → v.flag' &&& W64 512 = W64 0 → v.flag' &&& W64 128 ≠ W64 0 →
  v.ptr' = interface.mkOk (go.PointerType t) #q →
    {{ isPkgInit (PROP := IProp GF) pkg_id.reflect ∗ q ↦{dq} l }}
      (App (Val (v @!! Value.ty @!! go!"IsNil")) (Val #()))
    {{ RET #(decide (l = null)); q ↦{dq} l }}) ∧
  (∀ (v : Value) {Y : Type} [ZeroVal Y] [TypedPointsto (GF := GF) Y] {T : go.GoType}
    {elems : List go.InterfaceElem} [T ↓u go.InterfaceType elems] [IntoValTyped (GF := GF) Y T]
    (q : Loc) (dq : DFrac) (y : Y) (i : GoInterface),
  (#y : val) = #i → v.ptr' = interface.mkOk (go.PointerType T) #q → v.flag' &&& W64 31 = W64 20 →
    {{ isPkgInit (PROP := IProp GF) pkg_id.reflect ∗ q ↦{dq} y }}
      (App (Val (v @!! Value.ty @!! go!"IsNil")) (Val #()))
    {{ RET #(decide (i = interface.nil)); q ↦{dq} y }})

end spec

end Perennial
