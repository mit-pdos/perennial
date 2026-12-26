/-
`runtime.NumCPU`'s spec.
-/
module

public import Perennial.Proof.runtime.Base

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : runtime.Assumptions]

/-- `runtime.NumCPU()`: some integer. -/
abbrev runtime.NumCPU.spec : Prop :=
  {{ (True : IProp GF) }}
    (App (Val (@! NumCPU)) (Val #()))
  {{ (k : w64), RET #k; True }}

end spec

end Perennial
