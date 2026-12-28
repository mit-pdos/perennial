/-
`fmt.(*pp).handleMethods`'s spec.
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

/-- `p.handleMethods(verb)` of the argument `x` in `p.arg`:
* when Go formats `x` by its method `m` (`MethodArg`), without flags or with `plusV`, `verb` one of `s v x q`:
  calls `m`, which returns some `s` with `P s`, appends what `fmtString` writes for it (`StrOut`),
  and returns `true`;
* when `x`'s type has no formatting methods (`NoFormatMethods`), `F.sharpV' = false`, and
  `verb ≠ 'w'` (119): returns `false` and leaves the printer unchanged;
* the same when `x` is nil (`printValue` puts a nil interface that it reads out of a `Value` there),
  for the verb `v`. -/
abbrev fmt.pp.handleMethods.spec : Prop :=
  (∀ (p : Loc) (x : GoInterface) (ii : GoInterfaceOk) (m : GoString) (P : GoString → Prop)
    (bs : GoString) (plus : Bool) (wid prec : w64) (verb : w8),
    x = interface.ok ii → MethodArg ii m →
    (verb = verb_s ∨ verb = verb_v ∨ verb = verb_x ∨ verb = verb_q) →
    (verb = verb_x → ∀ s, P s → s.length < 2 ^ 62) →
    {{ isPkgInit (PROP := IProp GF) pkg_id.fmt ∗ isPrinterA (GF := GF) p x bs (vFlags plus) wid prec ∗
        methodSpec ii m P }}
      (App (Val (p @!! go.GoType.PointerType pp.ty @!! go!"handleMethods")) (Val #(W32 (uint.nat verb))))
    {{ RET #true; ∃ s o : GoString, ⌜P s ∧ StrOut verb s o⌝ ∗
        isPrinterA p x (bs ++ o) (vFlags plus) wid prec }}) ∧
  (∀ (p : Loc) (x : GoInterface) (ii : GoInterfaceOk) (bs : GoString) (F : fmtFlags)
    (wid prec : w64) (verb : w8),
    x = interface.ok ii → NoFormatMethods ii.ty → F.sharpV' = false → verb ≠ W8 119 →
    {{ isPkgInit (PROP := IProp GF) pkg_id.fmt ∗ isPrinterA (GF := GF) p x bs F wid prec }}
      (App (Val (p @!! go.GoType.PointerType pp.ty @!! go!"handleMethods")) (Val #(W32 (uint.nat verb))))
    {{ RET #false; isPrinterA p x bs F wid prec }}) ∧
  (∀ (p : Loc) (bs : GoString) (F : fmtFlags) (wid prec : w64), F.sharpV' = false →
    {{ isPkgInit (PROP := IProp GF) pkg_id.fmt ∗
        isPrinterA (GF := GF) p interface.nil bs F wid prec }}
      (App (Val (p @!! go.GoType.PointerType pp.ty @!! go!"handleMethods")) (Val #(W32 (uint.nat verb_v))))
    {{ RET #false; isPrinterA p interface.nil bs F wid prec }})

end spec

end Perennial
