/-
`strings.NewReader`'s spec.
-/
module

public import Perennial.Proof.strings.Base

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : strings.Assumptions]

/-- Create a reader at offset zero, with no previous rune. -/
abbrev strings.NewReader.spec : Prop :=
  ∀ (s : GoString),
    {{ (True : IProp GF) }}
      (App (Val (@! NewReader)) (Val #s))
    {{ (r : Loc), RET #r; r ↦ strings.Reader.mk s (W64 0) (W64 (-1)) }}

end spec

end Perennial
