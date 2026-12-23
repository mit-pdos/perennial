/-
`internal.strconv.dboxRoundUp64`'s spec.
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

/-- `dboxRoundUp64(phi, beta)` returns a word (which is not stated: the callers need only that it
returns), for a shift `beta` between 0 and 9. -/
abbrev internal.strconv.dboxRoundUp64.spec : Prop :=
  ∀ (phi : uint128) (beta : w64), betaOk beta →
    {{ (True : IProp GF) }}
      (App (App (Val (@! dboxRoundUp64)) (Val #phi)) (Val #beta))
    {{ (r : w64), RET #r; True }}

end spec

end Perennial
