/-
`internal.strconv.float64bits`'s spec.
-/
module

public import Perennial.Proof.internal.strconv.FtoaBasics

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : internal.strconv.Assumptions]

/-- `float64bits(f)` is `f`'s bits. -/
abbrev internal.strconv.float64bits.spec : Prop :=
  ∀ (f : w64),
    {{ (True : IProp GF) }}
      (App (Val (@! float64bits)) (Val #f))
    {{ RET #f; True }}

end spec

end Perennial
