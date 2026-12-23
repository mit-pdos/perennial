/-
`internal.strconv.dboxRange64`'s spec.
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

/-- `dboxRange64(phi, beta)` returns two words (which are not stated: the callers need only that it
returns), for a shift `beta` between 0 and 9. -/
abbrev internal.strconv.dboxRange64.spec : Prop :=
  ∀ (phi : uint128) (beta : w64), betaOk beta →
    {{ (True : IProp GF) }}
      (App (App (Val (@! dboxRange64)) (Val #phi)) (Val #beta))
    {{ (r s : w64), RET (PairV #r #s); True }}

end spec

end Perennial
