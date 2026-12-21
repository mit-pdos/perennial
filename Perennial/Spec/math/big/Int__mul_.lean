/- Specification of `math/big.Int.mul`. -/
module

public import Perennial.Proof.math.big.ProductInputs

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

/-- Multiply signed integers, with an optional scratch stack. -/
abbrev math.big.Int.mul.spec : Prop :=
  ∀ (stk : Loc) (n : w64) (p q r : Loc) (x y : _root_.Int),
    math.big.signedMulAt (GF := GF) (hG := hG) stk n p q r x y

end spec

end Perennial
