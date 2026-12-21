/- Specification of `math/big.Int.GCD`. -/
module

public import Perennial.Proof.math.big.IntegerGcd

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

open math.big in
/-- GCD and optional Bézout coefficients. -/
abbrev math.big.Int.GCD.spec : Prop :=
  ∀ (source : SliceArg)
    (p x y l m : Loc) (z0 x0 y0 a0 b0 : _root_.Int),
    (y ≠ null → source = none) → (a0 = 0 ∨ b0 = 0 → source = none) →
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ ownInt p z0 ∗ optionalInt x x0 ∗
        optionalInt y y0 ∗ argument source l a0 ∗ ownInt m b0 }}
      (App (App (App (App (Val (p @!! go.GoType.PointerType Int'.ty @!! go!"GCD"))
        (Val #x)) (Val #y)) (Val #l)) (Val #m))
    {{ RET #p; ownInt p (_root_.Int.gcd a0 b0) ∗ argument source l a0 ∗ ownInt m b0 ∗
        ∃ u v : _root_.Int, (if x = null then iprop(True) else
          if a0 < 0 then signedInt x u else ownInt x u) ∗ optionalInt y v ∗
          ⌜a0*u + b0*v = ↑(_root_.Int.gcd a0 b0) ∧
            (b0 ≠ 0 → -(b0.natAbs : _root_.Int) ≤ u ∧ u ≤ ↑b0.natAbs) ∧
            (b0.natAbs = 1 → u = 0) ∧
            (a0 = 0 ∨ b0 = 0 → u = a0.sign ∧ v = b0.sign)⌝ }}

open math.big in
/-- GCD with read shares of both inputs and writable optional Bézout coefficients. -/
abbrev math.big.Int.GCD.fracSpec (da db : DFrac) : Prop :=
  ∀ (p x y l m : Loc) (z0 x0 y0 a0 b0 : _root_.Int),
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ ownInt p z0 ∗ optionalInt x x0 ∗
        optionalInt y y0 ∗ ownInt l a0 da ∗ ownInt m b0 db }}
      (App (App (App (App (Val (p @!! go.GoType.PointerType Int'.ty @!! go!"GCD"))
        (Val #x)) (Val #y)) (Val #l)) (Val #m))
    {{ RET #p; ownInt p (_root_.Int.gcd a0 b0) ∗ ownInt l a0 da ∗ ownInt m b0 db ∗
        ∃ u v : _root_.Int, (if x = null then iprop(True) else
          if a0 < 0 then signedInt x u else ownInt x u) ∗ optionalInt y v ∗
          ⌜a0*u + b0*v = ↑(_root_.Int.gcd a0 b0) ∧
            (b0 ≠ 0 → -(b0.natAbs : _root_.Int) ≤ u ∧ u ≤ ↑b0.natAbs) ∧
            (b0.natAbs = 1 → u = 0) ∧
            (a0 = 0 ∨ b0 = 0 → u = a0.sign ∧ v = b0.sign)⌝ }}

end spec

end Perennial
