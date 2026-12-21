/- Specification of `math/big.Int.exp`. -/
module

public import Perennial.Proof.math.big.IntegerPower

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

/-- Signed exponentiation with an optional modulus and a choice of algorithms. -/
abbrev math.big.Int.exp.spec : Prop :=
  math.big.signedPower (GF := GF) (hG := hG)

end spec

end Perennial
