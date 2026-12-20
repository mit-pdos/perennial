/- Specification of `math/big.Int.ModInverse`. -/
module

public import Perennial.Proof.math.big.IntegerInverse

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

/-- For a nonzero modulus, return the canonical inverse or nil and preserve the receiver on failure. -/
abbrev math.big.Int.ModInverse.spec : Prop :=
  math.big.signedInverse (GF := GF) (hG := hG)

open math.big in
/-- Both inputs can be shared, including when normalization requires temporary copies. -/
abbrev math.big.Int.ModInverse.fracSpec (dg dn : DFrac) : Prop :=
  ∀ (p l m : Loc) (z g n : _root_.Int), n ≠ 0 →
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ ownInt p z ∗ ownInt l g dg ∗ ownInt m n dn }}
      (App (App (Val (p @!! go.GoType.PointerType Int'.ty @!! go!"ModInverse")) (Val #l)) (Val #m))
    {{ (ret : Loc), RET #ret; ownInt l g dg ∗ ownInt m n dn ∗
        if _root_.Int.gcd g n = 1 then iprop(⌜ret = p⌝ ∗ ∃ x : _root_.Int, ownInt p x ∗
          ⌜0 ≤ x ∧ x < ↑n.natAbs ∧ g*x % ↑n.natAbs = 1 % (n.natAbs : _root_.Int)⌝)
        else iprop(⌜ret = null⌝ ∗ ownInt p z) }}

end spec

end Perennial
