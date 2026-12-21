/- Specification of `math/big.Int.Quo`. -/
module

public import Perennial.Proof.math.big.Binary
public import Perennial.Proof.math.big.Vector
public import Perennial.Proof.math.big.DivisionShares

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

/-- Quotient truncated towards zero. -/
abbrev math.big.Int.Quo.spec : Prop :=
  ∀ (p q r : Loc) (x y : _root_.Int),
    y ≠ 0 →
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ math.big.binaryInputs p q r x y }}
      (App (App (Val (p @!! go.GoType.PointerType math.big.Int'.ty @!! go!"Quo")) (Val #q)) (Val #r))
    {{ RET #p; math.big.ownInt p (x.tdiv y) ∗ math.big.keptInputs p q r x y }}

abbrev math.big.Int.Quo.fracSpec : Prop :=
  math.big.fracDivision (GF := GF) (hG := hG) go!"Quo" _root_.Int.tdiv

end spec

end Perennial
