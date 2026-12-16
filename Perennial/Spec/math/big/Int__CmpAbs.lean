/-
`math/big.Int.CmpAbs`'s spec.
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

/-- Compare the absolute values, including a comparison with the receiver itself. -/
abbrev math.big.Int.CmpAbs.fracSpec (dq dr : DFrac) : Prop :=
  ∀ (p q : Loc) (x y : _root_.Int),
    {{ math.big.ownInt (GF := GF) p x dq ∗
        (if p = q then iprop(⌜x = y⌝) else math.big.ownInt q y dr) }}
      (App (Val (p @!! go.GoType.PointerType math.big.Int'.ty @!! go!"CmpAbs")) (Val #q))
    {{ RET #(W64 ((x.natAbs : _root_.Int) - y.natAbs).sign); math.big.ownInt p x dq ∗
        (if p = q then iprop(⌜x = y⌝) else math.big.ownInt q y dr) }}

abbrev math.big.Int.CmpAbs.spec : Prop :=
  math.big.Int.CmpAbs.fracSpec (GF := GF) (hG := hG) (.own 1) (.own 1)

end spec

end Perennial
