/- Specification of `math/big.Int.MulRange`. -/
module

public import Perennial.Proof.math.big.RangeProduct
public import Perennial.Proof.math.big.Vector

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

/-- Set the receiver to the inclusive product of a through b. The empty product is one. -/
abbrev math.big.Int.MulRange.spec : Prop :=
  ∀ (p : Loc) (z : _root_.Int) (a b : w64),
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ math.big.ownInt p z }}
      (App (App (Val (p @!! go.GoType.PointerType math.big.Int'.ty @!! go!"MulRange")) (Val #a)) (Val #b))
    {{ RET #p; math.big.ownInt p (math.big.rangeProduct (sint.Z a) (sint.Z b)) }}

end spec

end Perennial
