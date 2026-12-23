/-
`internal.strconv.mulLog10_2MinusLog10_4Over3`'s spec.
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

/-- `mulLog10_2MinusLog10_4Over3(x)` is `log10_2m x`. -/
abbrev internal.strconv.mulLog10_2MinusLog10_4Over3.spec : Prop :=
  ∀ (x : w64),
    {{ (True : IProp GF) }}
      (App (Val (@! mulLog10_2MinusLog10_4Over3)) (Val #x))
    {{ RET #(log10_2m x); True }}

end spec

end Perennial
