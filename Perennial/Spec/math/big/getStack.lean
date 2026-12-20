/-
`math/big.getStack`'s spec.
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

/-- Obtain an empty scratch stack from the pool or allocate one. -/
abbrev math.big.getStack.spec : Prop :=
  {{ isPkgInit (PROP := IProp GF) pkg_id.math.big }}
    (App (Val (@! getStack)) (Val #()))
  {{ (p : Loc), RET #p; ownStack p (W64 0) }}

end spec

end Perennial
