/-
`internal.strconv.dboxMulPow64`'s spec.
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

/-- `dboxMulPow64(u, phi)` returns a word and a boolean (which ones are not stated: the callers need
only that it returns). -/
abbrev internal.strconv.dboxMulPow64.spec : Prop :=
  ∀ (u : w64) (phi : uint128),
    {{ isPkgInit (PROP := IProp GF) pkg_id.internal.strconv }}
      (App (App (Val (@! dboxMulPow64)) (Val #u)) (Val #phi))
    {{ (r : w64) (b : Bool), RET (PairV #r #b); True }}

end spec

end Perennial
