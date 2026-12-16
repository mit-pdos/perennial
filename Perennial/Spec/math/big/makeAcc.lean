/-
`math/big.makeAcc`'s spec.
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

/-- The direction of a non-exact rounding, Above or Below. -/
abbrev math.big.makeAcc.spec : Prop :=
  ∀ above : Bool,
    {{ (True : IProp GF) }}
      (App (Val (@! makeAcc)) (Val #above))
    {{ RET #(if above then W8 1 else W8 (-1)); True }}

end spec

end Perennial
