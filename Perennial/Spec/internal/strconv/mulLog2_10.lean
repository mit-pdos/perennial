/-
`internal.strconv.mulLog2_10`'s spec.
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

/-- `mulLog2_10(x)` is `log2_10 x`. -/
abbrev internal.strconv.mulLog2_10.spec : Prop :=
  ∀ (x : w64),
    {{ (True : IProp GF) }}
      (App (Val (@! mulLog2_10)) (Val #x))
    {{ RET #(log2_10 x); True }}

end spec

end Perennial
