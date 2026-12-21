/- Specification of `math/big.nat.expNNMontgomery`. -/
module

public import Perennial.Proof.math.big.MontgomeryPower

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

/-- Exponentiation for odd moduli, with arbitrary base and exponent. -/
abbrev math.big.nat.expNNMontgomery.spec : Prop :=
  ∀ (p : Loc) (sn : w64) (s x y m : GoSlice) (ws xs ys ms : List w64) (dx dy dm : DFrac),
    math.big.natNormalized xs → math.big.natNormalized ms → math.big.natValue ms % 2 = 1 →
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ math.big.optionalStack p sn ∗
        s ↦* ws ∗ ownSliceCap w64 s (DFrac.own 1) ∗ x ↦*{dx} xs ∗ y ↦*{dy} ys ∗ m ↦*{dm} ms }}
      (App (App (App (App (Val (s @!! math.big.nat.ty @!! go!"expNNMontgomery")) (Val #p)) (Val #x))
        (Val #y)) (Val #m))
    {{ (r : GoSlice), RET #r; ∃ rs : List w64, math.big.optionalStack p sn ∗
        x ↦*{dx} xs ∗ y ↦*{dy} ys ∗ m ↦*{dm} ms ∗ r ↦* rs ∗ ownSliceCap w64 r (DFrac.own 1) ∗
        ⌜math.big.natNormalized rs ∧ math.big.natValue rs = math.big.natValue xs ^ (math.big.natValue ys).toNat % math.big.natValue ms⌝ }}

end spec

end Perennial
