/-
`crypto.internal.rand.IsDefaultReader`'s spec.
-/
module

public import Perennial.Proof.crypto.internal.rand.Base

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : crypto.internal.rand.Assumptions]

/-- `IsDefaultReader(r)` (`_, ok := r.(drbg.DefaultReader)`) is `true` for the default reader. -/
abbrev crypto.internal.rand.IsDefaultReader.spec : Prop :=
  {{ (True : IProp GF) }}
    (App (Val (@! IsDefaultReader)) (Val #defaultReader))
  {{ RET #true; True }}

end spec

end Perennial
