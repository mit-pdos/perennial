/-
`log.Fatalf`'s spec.
-/
module

public import Perennial.Proof.log.Base

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : log.Assumptions]

/-- `log.Fatalf(format, v...)` does not return: the process exits (`os.Exit(1)`). The output is not modelled, and the
model (a Go model, `goose/model/overlay/log`) reads no operand and calls no method of one, as
`log.Printf`'s does, so the operands need nothing. -/
abbrev log.Fatalf.spec : Prop :=
  ∀ (format : GoString) (v : GoSlice),
    {{ isPkgInit (PROP := IProp GF) pkg_id.log }}
      (App (App (Val (@! Fatalf)) (Val #format)) (Val #v))
    {{ RET #(); False }}

end spec

end Perennial
