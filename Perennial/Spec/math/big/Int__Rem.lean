/- Specification of `math/big.Int.Rem`. -/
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

/-- Remainder with the sign of the dividend unless zero. -/
abbrev math.big.Int.Rem.spec : Prop :=
  ∀ (p q r : Loc) (x y : _root_.Int),
    y ≠ 0 →
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ math.big.binaryInputs p q r x y }}
      (App (App (Val (p @!! go.GoType.PointerType math.big.Int'.ty @!! go!"Rem")) (Val #q)) (Val #r))
    {{ RET #p; math.big.ownInt p (x.tmod y) ∗ math.big.keptInputs p q r x y }}

abbrev math.big.Int.Rem.fracSpec : Prop :=
  math.big.fracDivision (GF := GF) (hG := hG) go!"Rem" _root_.Int.tmod

end spec

end Perennial
