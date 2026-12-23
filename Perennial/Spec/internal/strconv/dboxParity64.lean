/-
`internal.strconv.dboxParity64`'s spec.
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

/-- `dboxParity64(mant2, phi, beta)` returns two booleans (which are not stated: the callers need
only that it returns), for a shift `beta` between 0 and 9. -/
abbrev internal.strconv.dboxParity64.spec : Prop :=
  ∀ (mant2 : w64) (phi : uint128) (beta : w64), betaOk beta →
    {{ isPkgInit (PROP := IProp GF) pkg_id.internal.strconv }}
      (App (App (App (Val (@! dboxParity64)) (Val #mant2)) (Val #phi)) (Val #beta))
    {{ (r b : Bool), RET (PairV #r #b); True }}

end spec

end Perennial
