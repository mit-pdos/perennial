/-
`unicode/utf8.DecodeRune`'s spec.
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

/-- `DecodeRune(p)`: the first rune of the bytes of `p` and its width, `0` for an empty `p` and otherwise between `1` and
`len(p)` (`decodeWidthOk`); for a non-empty `p`, the rune and width that a range loop over a string of these bytes decodes first
(`go.decodeRune bs 0`: `U+FFFD` and width 1 for an invalid sequence). As `DecodeRuneInString`. -/
abbrev unicode.utf8.DecodeRune.spec : Prop :=
  ∀ (p : GoSlice) (bs : List w8) (dq : DFrac),
    {{ isPkgInit (PROP := IProp GF) pkg_id.unicode.utf8 ∗ p ↦*{dq} bs }}
      (App (Val (@! DecodeRune)) (Val #p))
    {{ (r : w32) (size : w64), RET (PairV #r #size); p ↦*{dq} bs ∗ ⌜unicode.utf8.decodeWidthOk bs size ∧
        (bs ≠ [] → r = (go.decodeRune bs 0).1 ∧ sint.nat size = (go.decodeRune bs 0).2)⌝ }}

end spec

end Perennial
