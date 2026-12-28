/-
`fmt.(*pp).printValue`'s spec.
-/
module

public import Perennial.Proof.fmt.PrintDefs

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : fmt.Assumptions]

/-- `p.printValue(value, verb, depth)`:
* at depth 0, for scalar `reflect.Value`s (`Bool`, signed integers, unsigned
  integers, and `String`, including named types): reads the underlying value via `reflect.Value`'s
  getter and delegates to `fmtBool` / `fmtInteger` / `fmtString`, setting `p.arg = nil` and returning
  the value's points-to;
* for `%v`, or `%+v` if `plus`, of a `Value` that holds a printable value `t` (`HoldsTree`: a scalar,
  a value with a `String` or `Error` method, an interface, a struct, a slice or a map, nested in any
  way, by the `Value`'s read-only bits) at a depth `n` at which it is printed as `t.textV` says
  (`Tree.At`: a value with a method below the top, a pointer at the top, held as `ValueOf` holds it,
  without `flagIndir`): appends `t.textV plus`, and gives back what it read. -/
abbrev fmt.pp.printValue.spec : Prop :=
  (∀ {T : go.GoType} [T ↓u go.bool] [go.NotLayoutModelled T]
    (p q : Loc) (dq : DFrac) (b : Bool) (v : reflect.Value) (bs : GoString)
    (plus : Bool) (wid prec : w64) (verb : w8),
    reflect.Value.isIndirect v (W64 1) T q →
    (verb = verb_v ∨ verb = verb_t) →
    {{ isPkgInit (PROP := IProp GF) pkg_id.fmt ∗ isPrinter p bs (vFlags plus) wid prec ∗ q ↦{dq} b }}
      (App (App (App (Val (p @!! go.GoType.PointerType pp.ty @!! go!"printValue")) (Val #v))
        (Val #(W32 (uint.nat verb)))) (Val #(W64 0)))
    {{ RET #(); isPrinterA p interface.nil (bs ++ if b then go!"true" else go!"false") (vFlags plus) wid prec ∗
        q ↦{dq} b }}) ∧
  (∀ {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V] {T u : go.GoType} [T ↓u u]
    [IntoValTyped (GF := GF) V T] (p q : Loc) (dq : DFrac) (x : V) (y : w64)
    [go.IsGoStepPureDet (Convert T go.int64) #x (Val #y)]
    (v : reflect.Value) {k : w64} (bs : GoString) (md : Mod) (verb : w8),
    go.isInterfaceType u = false → go.isUntypedNil u = false →
    go.convertExposed T = false →
    reflect.Value.isIndirect v k T q →
    k ∈ [W64 2, W64 3, W64 4, W64 5, W64 6] →
    md.IntOk verb →
    {{ isPkgInit (PROP := IProp GF) pkg_id.fmt ∗ isPrinter p bs md.flags md.wid md.precW ∗ q ↦{dq} x }}
      (App (App (App (Val (p @!! go.GoType.PointerType pp.ty @!! go!"printValue")) (Val #v))
        (Val #(W32 (uint.nat verb)))) (Val #(W64 0)))
    {{ RET #(); isPrinterA p interface.nil (bs ++ md.intOut verb (sint.Z y)) md.flags md.wid md.precW ∗
        q ↦{dq} x }}) ∧
  (∀ {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V] {T u : go.GoType} [T ↓u u]
    [IntoValTyped (GF := GF) V T] (p q : Loc) (dq : DFrac) (x : V) (y : w64)
    [go.IsGoStepPureDet (Convert T go.uint64) #x (Val #y)]
    (v : reflect.Value) {k : w64} (bs : GoString) (md : Mod) (verb : w8),
    go.isInterfaceType u = false → go.isUntypedNil u = false →
    go.convertExposed T = false →
    reflect.Value.isIndirect v k T q →
    k ∈ [W64 7, W64 8, W64 9, W64 10, W64 11, W64 12] →
    md.IntOk verb →
    {{ isPkgInit (PROP := IProp GF) pkg_id.fmt ∗ isPrinter p bs md.flags md.wid md.precW ∗ q ↦{dq} x }}
      (App (App (App (Val (p @!! go.GoType.PointerType pp.ty @!! go!"printValue")) (Val #v))
        (Val #(W32 (uint.nat verb)))) (Val #(W64 0)))
    {{ RET #(); isPrinterA p interface.nil (bs ++ md.intOut verb (uint.Z y)) md.flags md.wid md.precW ∗
        q ↦{dq} x }}) ∧
  (∀ {T : go.GoType} [T ↓u go.string] [go.NotLayoutModelled T]
    (p q : Loc) (dq : DFrac) (s : GoString) (v : reflect.Value) (bs : GoString)
    (plus : Bool) (wid prec : w64) (verb : w8),
    reflect.Value.isIndirect v (W64 24) T q →
    (verb = verb_s ∨ verb = verb_v ∨ verb = verb_x ∨ verb = verb_q) →
    (verb = verb_x → s.length < 2 ^ 62) →
    {{ isPkgInit (PROP := IProp GF) pkg_id.fmt ∗ isPrinter p bs (vFlags plus) wid prec ∗ q ↦{dq} s }}
      (App (App (App (Val (p @!! go.GoType.PointerType pp.ty @!! go!"printValue")) (Val #v))
        (Val #(W32 (uint.nat verb)))) (Val #(W64 0)))
    {{ RET #(); ∃ o : GoString, ⌜StrOut verb s o⌝ ∗
        isPrinterA p interface.nil (bs ++ o) (vFlags plus) wid prec ∗ q ↦{dq} s }}) ∧
  (∀ {T : go.GoType} (X : GoVal (GF := GF) T) (t : Tree) (R : IProp GF) (p : Loc)
    (v : reflect.Value) (dq : DFrac) (bs : GoString) (plus : Bool) (n : Nat),
    HoldsTree (v.flag' &&& W64 96) T X t R → t.At n →
    (t.isPtr = true → v.flag' &&& W64 128 = W64 0) →
    {{ isPkgInit (PROP := IProp GF) pkg_id.fmt ∗ isPrinter p bs (vFlags plus) (W64 0) (W64 0) ∗
        v.holds T dq X.x ∗ R }}
      (App (App (App (Val (p @!! go.GoType.PointerType pp.ty @!! go!"printValue")) (Val #v))
        (Val #(W32 (uint.nat verb_v)))) (Val #(W64 n)))
    {{ RET #(); isPrinter p (bs ++ t.textV plus) (vFlags plus) (W64 0) (W64 0) ∗ v.holds T dq X.x ∗
        R }})

end spec

end Perennial
