/-
`internal.strconv.uadd128`'s spec.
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

/-- `uadd128(u, n)`, `u + n`: a `uint128` (which one is not stated: the callers need only that it
returns). -/
abbrev internal.strconv.uadd128.spec : Prop :=
  ∀ (u : uint128) (n : w64),
    {{ (True : IProp GF) }}
      (App (App (Val (@! uadd128)) (Val #u)) (Val #n))
    {{ (r : uint128), RET #r; True }}

end spec

end Perennial
