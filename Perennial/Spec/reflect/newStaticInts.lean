/-
`reflect.newStaticInts`'s spec.
-/
module

public import Perennial.Proof.reflect.Base

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : reflect.Assumptions]

/-- `newStaticInts()`: a new slice of 0, 1, ..., 255. The package's initializer calls it, so it
needs no initialized package. -/
abbrev reflect.newStaticInts.spec : Prop :=
  {{ (True : IProp GF) }}
    (App (Val (@! newStaticInts)) (Val #()))
  {{ (sl : GoSlice), RET #sl; sl ↦* staticIntsVal }}

end spec

end Perennial
