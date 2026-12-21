/-
`math/big.(*Int).Add`'s spec.
-/
module

public import Perennial.Proof.math.big.Binary
public import Perennial.Proof.math.big.Fractional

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

/-- Set p to x + y and return p. Both inputs may alias each other or p. -/
abbrev math.big.Int.Add.spec : Prop :=
  ∀ (p q r : Loc) (x y : _root_.Int),
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ math.big.binaryInputs p q r x y }}
      (App (App (Val (p @!! go.GoType.PointerType math.big.Int'.ty @!! go!"Add")) (Val #q)) (Val #r))
    {{ RET #p; math.big.ownInt p (x + y) ∗ math.big.keptInputs p q r x y }}

abbrev math.big.Int.Add.fracSpec : Prop :=
  math.big.fracBinary (GF := GF) (hG := hG) go!"Add" (· + ·)

end spec

end Perennial
