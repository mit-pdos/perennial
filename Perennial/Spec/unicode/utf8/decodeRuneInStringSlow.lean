/-
`unicode/utf8.decodeRuneInStringSlow`'s spec.
-/
module

public import Perennial.Proof.unicode.utf8.Base
public import Perennial.Proof.github_com.mit_pdos.perennial.goose.model.strings.Base

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : unicode.utf8.Assumptions]

/-- `decodeRuneInStringSlow(s)` (`DecodeRuneInString` past its ASCII fast path): as `DecodeRuneInString`, a width with `decodeWidthOk`, and for a non-empty `s` the rune and width
`go.decodeRune s 0`. -/
abbrev unicode.utf8.decodeRuneInStringSlow.spec : Prop :=
  ∀ (s : GoString),
    {{ isPkgInit (PROP := IProp GF) pkg_id.unicode.utf8 }}
      (App (Val (@! decodeRuneInStringSlow)) (Val #s))
    {{ (r : w32) (size : w64), RET (PairV #r #size); ⌜unicode.utf8.decodeWidthOk s size ∧
        (s ≠ [] → r = (go.decodeRune s 0).1 ∧ sint.nat size = (go.decodeRune s 0).2)⌝ }}

end spec

end Perennial
