/- Specification of `math/big.Int.ModSqrt`. -/
module

public import Perennial.Proof.math.big.ModularRoot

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
/-- Return a square root modulo an odd prime p or nil if none exists.
The input may be signed and arbitrarily large. -/
abbrev math.big.Int.ModSqrt.spec : Prop :=
  ∀ (dst src prime : Loc) (z x p : _root_.Int), OddPrime p →
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ ownInt dst z ∗ ownInt src x ∗ ownInt prime p }}
      (App (App (Val (dst @!! go.GoType.PointerType Int'.ty @!! go!"ModSqrt"))
        (Val #src)) (Val #prime))
    {{ (ret : Loc), RET #ret; ownInt src x ∗ ownInt prime p ∗
      if ret = null then iprop(ownInt dst z ∗ ⌜∀ y : _root_.Int, y^2%p ≠ x%p⌝)
      else iprop(⌜ret = dst⌝ ∗ ∃ y : _root_.Int, ownInt dst y ∗ ⌜0 ≤ y ∧ y < p ∧ y^2 % p = x % p⌝) }}

end spec

end Perennial
