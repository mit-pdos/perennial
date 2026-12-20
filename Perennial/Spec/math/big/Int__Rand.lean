/-
`math/big.Int.Rand`'s spec.
-/
module

public import Perennial.Proof.math.big.Base
public import Perennial.Proof.math.rand.Base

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

/-- With a local generator from `rand.New(rand.NewSource(seed))`, store a value in
`[0, x)` for positive `x`, or zero otherwise. The limit may be the receiver.
This specifies the range on return and leaves the distribution open. -/
abbrev math.big.Int.Rand.spec : Prop :=
  ∀ (p r q : Loc) (z x : _root_.Int),
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ math.rand.ownLocalRand r ∗ ownInt q x ∗
        (if p = q then iprop(True) else ownInt p z) }}
      (App (App (Val (p @!! go.GoType.PointerType Int'.ty @!! go!"Rand")) (Val #r)) (Val #q))
    {{ RET #p; math.rand.ownLocalRand r ∗
        (if p = q then iprop(True) else ownInt q x) ∗
        ∃ y : _root_.Int, ownInt p y ∗ ⌜if 0 < x then 0 ≤ y ∧ y < x else y = 0⌝ }}

end spec

end Perennial
