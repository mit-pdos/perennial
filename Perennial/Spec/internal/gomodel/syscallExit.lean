/-
`internal.gomodel.syscallExit`'s spec.
-/
module

public import Perennial.Proof.internal.gomodel.Base

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : internal.gomodel.Assumptions]

/-- `gomodel.syscallExit(code)` (`syscall.Exit`, by its symbol) does not return: the process ends
(`TrustedCode/internal/gomodel.lean`). It reads no package variable, so it needs no initialized
package. -/
abbrev internal.gomodel.syscallExit.spec : Prop :=
  ∀ (code : w64),
    {{ (True : IProp GF) }}
      (App (Val (@! internal.gomodel.syscallExit)) (Val #code))
    {{ RET #(); False }}

end spec

end Perennial
