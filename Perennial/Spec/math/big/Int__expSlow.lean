/- Specification of `math/big.Int.expSlow`. -/
module

public import Perennial.Proof.math.big.IntegerPower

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

/-- Signed exponentiation. A negative exponent with a nonzero modulus uses the
modular inverse and Go's original-base sign correction. The receiver may alias
the exponent. -/
abbrev math.big.Int.expSlow.spec : Prop :=
  ∀ (p q l m : Loc) (z x y n : _root_.Int),
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ math.big.ownInt p z ∗ math.big.ownInt q x ∗
      math.big.exponentSlot p l z y ∗ math.big.powerModulus m n }}
      (App (App (App (Val (p @!! go.GoType.PointerType math.big.Int'.ty @!! go!"expSlow"))
        (Val #q)) (Val #l)) (Val #m))
    {{ (ret : Loc), RET #ret; math.big.ownInt q x ∗ math.big.exponentSlot p l z y ∗
        math.big.powerModulus m n ∗ math.big.powerOutput p ret z x y n }}

end spec

end Perennial
