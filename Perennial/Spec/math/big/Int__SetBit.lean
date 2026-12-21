/-
`math/big.(*Int).SetBit`'s spec.
-/
module

public import Perennial.Proof.math.big.BitUpdate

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

/-- Replace bit i by b and preserve every other bit, including sign extension. -/
abbrev math.big.Int.SetBit.spec : Prop :=
  ∀ (p q : Loc) (z x : _root_.Int) (i b : w64), 0 ≤ sint.Z i → uint.Z b ≤ 1 →
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ math.big.ownInt q x ∗
        (if p = q then iprop(True) else math.big.ownInt p z) }}
      (App (App (App (Val (p @!! go.GoType.PointerType math.big.Int'.ty @!! go!"SetBit"))
        (Val #q)) (Val #i)) (Val #b))
    {{ RET #p; ∃ y : _root_.Int, math.big.ownInt p y ∗
        (if p = q then iprop(True) else math.big.ownInt q x) ∗
        ⌜math.big.writesBit x i.toNat (uint.Z b) y⌝ }}

end spec

end Perennial
