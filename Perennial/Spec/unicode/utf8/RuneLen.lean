/-
`unicode/utf8.RuneLen`'s spec.
-/
module

public import Perennial.Proof.unicode.utf8.Base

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

/-- `RuneLen(r)`: the number of bytes of `r`'s UTF-8 encoding, or -1 if `r` is not a code point that UTF-8 can encode. -/
abbrev unicode.utf8.RuneLen.spec : Prop :=
  ∀ (r : w32),
    {{ isPkgInit (PROP := IProp GF) pkg_id.unicode.utf8 }}
      (App (Val (@! RuneLen)) (Val #r))
    {{ RET #(if 0 ≤ sint.Z r ∧ sint.Z r < 0xD800 ∨ 0xDFFF < sint.Z r ∧ sint.Z r ≤ 0x10FFFF
          then W64 (go.runeString (sint.Z r)).length else W64 (-1)); True }}

end spec

end Perennial
