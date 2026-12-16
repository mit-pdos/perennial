/- Specification of `math/big.Int.Mod`. -/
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

/-- Nonnegative Euclidean remainder. -/
abbrev math.big.Int.Mod.spec : Prop :=
  ∀ (p q r : Loc) (x y : _root_.Int),
    y ≠ 0 →
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ math.big.binaryInputs p q r x y }}
      (App (App (Val (p @!! go.GoType.PointerType math.big.Int'.ty @!! go!"Mod")) (Val #q)) (Val #r))
    {{ RET #p; math.big.ownInt p (x % y) ∗ math.big.keptInputs p q r x y }}

abbrev math.big.Int.Mod.fracSpec : Prop :=
  math.big.fracDivision (GF := GF) (hG := hG) go!"Mod" (· % ·)

end spec

end Perennial
