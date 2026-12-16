/- Specification of `math/big.Int.Sqrt`. -/
module

public import Perennial.Proof.math.big.Newton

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

/-- Floor square root for nonnegative inputs. In-place calls are allowed. -/
abbrev math.big.Int.Sqrt.spec : Prop :=
  ∀ (p q : Loc) (z x : _root_.Int), 0 ≤ x →
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ math.big.ownInt q x ∗
        (if p = q then iprop(True) else math.big.ownInt p z) }}
      (App (Val (p @!! go.GoType.PointerType math.big.Int'.ty @!! go!"Sqrt")) (Val #q))
    {{ RET #p; math.big.ownInt p (math.big.floorRoot x) ∗ (if p = q then iprop(True) else math.big.ownInt q x) }}

end spec

end Perennial
