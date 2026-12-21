/-
`math/big.greaterThan`'s spec.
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

/-- Compare two unsigned double words. -/
abbrev math.big.greaterThan.spec : Prop :=
  ∀ (a b c d : w64),
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big }}
      (App (App (App (App (Val (@! greaterThan)) (Val #a)) (Val #b)) (Val #c)) (Val #d))
    {{ RET #(decide (uint.Z a * 2 ^ 64 + uint.Z b > uint.Z c * 2 ^ 64 + uint.Z d)); True }}

end spec

end Perennial
