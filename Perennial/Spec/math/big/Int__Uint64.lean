/-
`math/big.(*Int).Uint64`'s spec.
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

/-- `(*Int).Uint64` of a `big.Int` holding `z` returns its unsigned value within range and preserves `z`. -/
abbrev math.big.Int.Uint64.fracSpec (dq : DFrac) : Prop :=
  ∀ (p : Loc) (z : _root_.Int), 0 ≤ z ∧ z < 2 ^ 64 →
    {{ math.big.ownInt (GF := GF) p z dq }}
      (App (Val (p @!! go.GoType.PointerType math.big.Int'.ty @!! go!"Uint64")) (Val #()))
    {{ RET #(W64 z); math.big.ownInt p z dq }}

abbrev math.big.Int.Uint64.spec : Prop :=
  math.big.Int.Uint64.fracSpec (GF := GF) (hG := hG) (.own 1)

end spec

end Perennial
