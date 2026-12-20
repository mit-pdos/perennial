/-
`math/big.Int.Abs`'s spec.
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

/-- Store (x.natAbs : _root_.Int) at p and return p. The source can be the receiver itself. -/
abbrev math.big.Int.Abs.spec : Prop :=
  ∀ (p q : Loc) (z x : _root_.Int),
    {{ math.big.ownInt (GF := GF) q x ∗
        (if p = q then iprop(True) else math.big.ownInt p z) }}
      (App (Val (p @!! go.GoType.PointerType math.big.Int'.ty @!! go!"Abs")) (Val #q))
    {{ RET #p; math.big.ownInt p (x.natAbs : _root_.Int) ∗
        (if p = q then iprop(True) else math.big.ownInt q x) }}

abbrev math.big.Int.Abs.fracSpec (dq : DFrac) : Prop :=
  ∀ (p q : Loc) (z x : _root_.Int),
    {{ math.big.ownInt (GF := GF) q x (if p = q then .own 1 else dq) ∗
        (if p = q then iprop(True) else math.big.ownInt p z) }}
      (App (Val (p @!! go.GoType.PointerType math.big.Int'.ty @!! go!"Abs")) (Val #q))
    {{ RET #p; math.big.ownInt p (x.natAbs : _root_.Int) ∗
        (if p = q then iprop(True) else math.big.ownInt q x dq) }}

end spec

end Perennial
