/-
`fmt.(*pp).fmtString`'s spec.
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

/-- `p.fmtString(v, verb)` without flags (or with `plusV`, which it does not read), `verb` one of `s v x q`: appends `v` (`s`, `v`), its
hexadecimal (`x`), or `v` quoted (`q`, some string: `StrOut`). -/
abbrev fmt.pp.fmtString.spec : Prop :=
  ∀ (p : Loc) (x : GoInterface) (bs : GoString) (plus : Bool) (wid prec : w64) (v : GoString) (verb : w8),
    (verb = verb_s ∨ verb = verb_v ∨ verb = verb_x ∨ verb = verb_q) →
    (verb = verb_x → v.length < 2 ^ 62) →
    {{ isPkgInit (PROP := IProp GF) pkg_id.fmt ∗ isPrinterA (GF := GF) p x bs (vFlags plus) wid prec }}
      (App (App (Val (p @!! go.GoType.PointerType pp.ty @!! go!"fmtString")) (Val #v)) (Val #(W32 (uint.nat verb))))
    {{ RET #(); ∃ o : GoString, ⌜StrOut verb v o⌝ ∗ isPrinterA p x (bs ++ o) (vFlags plus) wid prec }}

end spec

end Perennial
