/-
`internal.strconv.dboxPow64`'s spec.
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

/-- `dboxPow64(k, e)` of an exponent `k` of the table: some `uint128` (which is not stated) and
the shift `betaOf k e`. -/
abbrev internal.strconv.dboxPow64.spec : Prop :=
  ∀ (k e : w64), powOk k →
    {{ isPkgInit (PROP := IProp GF) pkg_id.internal.strconv }}
      (App (App (Val (@! dboxPow64)) (Val #k)) (Val #e))
    {{ (r : uint128), RET (PairV #r #(betaOf k e)); True }}

end spec

end Perennial
