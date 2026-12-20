/-
`math/big.(*Int).AndNot`'s spec.
-/
module

public import Perennial.Proof.math.big.Bitwise
public import Perennial.Proof.math.big.Binary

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

/-- Apply AndNot to all bits of x and y. The result may replace either input. -/
abbrev math.big.Int.AndNot.spec : Prop :=
  ∀ (p q r : Loc) (x y : _root_.Int),
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ math.big.binaryInputs p q r x y }}
      (App (App (Val (p @!! go.GoType.PointerType math.big.Int'.ty @!! go!"AndNot")) (Val #q)) (Val #r))
    {{ RET #p; ∃ z : _root_.Int, math.big.ownInt p z ∗ math.big.keptInputs p q r x y ∗
        ⌜math.big.bitwise (fun a b => a && !b) x y z⌝ }}

end spec

end Perennial
