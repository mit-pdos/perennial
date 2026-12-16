/- Specification of `math/big.Int.QuoRem`. -/
module

public import Perennial.Proof.math.big.DivisionInputs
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

/-- Truncated quotient and remainder in separate destinations. -/
abbrev math.big.Int.QuoRem.spec : Prop :=
  ∀ (p q r t : Loc) (x y : _root_.Int),
    y ≠ 0 →
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ math.big.divisionInputs p t q r x y }}
      (App (App (App (Val (p @!! go.GoType.PointerType math.big.Int'.ty @!! go!"QuoRem"))
        (Val #q)) (Val #r)) (Val #t))
    {{ RET (PairV #p #t); math.big.ownInt p (x.tdiv y) ∗ math.big.ownInt t (x.tmod y) ∗ math.big.divisionKept p t q r x y }}

abbrev math.big.Int.QuoRem.fracSpec : Prop :=
  ∀ (p q r t : Loc) (z w x y : _root_.Int) (d e : DFrac),
    y ≠ 0 →
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ math.big.pairInputs p t q r z w x y d e }}
      (App (App (App (Val (p @!! go.GoType.PointerType math.big.Int'.ty @!! go!"QuoRem"))
        (Val #q)) (Val #r)) (Val #t))
    {{ RET (PairV #p #t); math.big.ownInt p (x.tdiv y) ∗ math.big.ownInt t (x.tmod y) ∗ math.big.pairKept p t q r x y d e }}

end spec

end Perennial
