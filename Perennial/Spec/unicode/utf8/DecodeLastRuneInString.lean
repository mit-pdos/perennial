/-
`unicode/utf8.DecodeLastRuneInString`'s spec.
-/
module

public import Perennial.Proof.unicode.utf8.DecodeLast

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

/-- `DecodeLastRuneInString(s)`: the last rune of `s` and its width; `U+FFFD` and `0` for an empty
`s`. For a non-empty `s` it is the last rune a range loop over `s` decodes, the runes before it being
those of `s` without its last `size` bytes (`U+FFFD` and width 1 for an invalid sequence). -/
abbrev unicode.utf8.DecodeLastRuneInString.spec : Prop :=
  ∀ (s : GoString),
    {{ isPkgInit (PROP := IProp GF) pkg_id.unicode.utf8 }}
      (App (Val (@! DecodeLastRuneInString)) (Val #s))
    {{ (r : w32) (size : w64), RET (PairV #r #size);
        ⌜(s = [] → r = go.runeError ∧ size = W64 0) ∧
          (s ≠ [] → 1 ≤ sint.Z size ∧ sint.Z size ≤ s.length ∧
            go.runes s = go.runes (s.take (s.length - sint.nat size)) ++
              [(s.length - sint.nat size, r)])⌝ }}

end spec

end Perennial
