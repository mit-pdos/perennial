/-
`math/big.stack.free`'s spec.
-/
module

public import Perennial.Proof.math.big.Base

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : math.big.Assumptions]

/-- Reset a scratch stack and return it to the pool. -/
abbrev math.big.stack.free.spec : Prop :=
  ∀ (p : Loc) (n : w64),
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ ownStack p n }}
      (App (Val (p @!! go.GoType.PointerType stack.ty @!! go!"free")) (Val #()))
    {{ RET #(); True }}

end spec

end Perennial
