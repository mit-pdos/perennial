/-
`time.Duration.String`'s spec.
-/
module

public import Perennial.Proof.time.DurationText

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : time.Assumptions]

/-- `d.String()`: the duration in Go's `72h3m0.5s` form (`time.durationString`). It needs nothing. -/
abbrev time.Duration.String.spec : Prop :=
  ∀ (d : time.Duration),
  {{ (True : IProp GF) }}
    (App (Val (d @!! time.Duration.ty @!! go!"String")) (Val #()))
  {{ RET #(time.durationString (sint.Z d)); True }}

end spec

end Perennial
