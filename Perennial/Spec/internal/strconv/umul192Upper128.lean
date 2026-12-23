/-
`internal.strconv.umul192Upper128`'s spec.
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

/-- `umul192Upper128(x, y)`, the high 128 bits of `x * y`: a `uint128` (which one is not stated: the
callers need only that it returns). -/
abbrev internal.strconv.umul192Upper128.spec : Prop :=
  ∀ (x : w64) (y : uint128),
    {{ isPkgInit (PROP := IProp GF) pkg_id.internal.strconv }}
      (App (App (Val (@! umul192Upper128)) (Val #x)) (Val #y))
    {{ (r : uint128), RET #r; True }}

end spec

end Perennial
