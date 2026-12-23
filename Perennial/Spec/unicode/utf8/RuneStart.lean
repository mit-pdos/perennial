/-
`unicode/utf8.RuneStart`'s spec.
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

/-- `RuneStart(b)`: whether `b` could be the first byte of an encoded rune, that is, is not a
continuation byte (`10xxxxxx`). -/
abbrev unicode.utf8.RuneStart.spec : Prop :=
  ∀ (b : w8),
    {{ (True : IProp GF) }}
      (App (Val (@! RuneStart)) (Val #b))
    {{ RET #(decide (¬ unicode.utf8.isCont b)); True }}

end spec

end Perennial
