/- Specification of `math/big.Jacobi`. -/
module

public import Perennial.Proof.math.big.JacobiAlgorithm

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

/-- Jacobi symbol with an odd signed denominator. -/
abbrev math.big.Jacobi.spec : Prop :=
  math.big.jacobiArgs (GF := GF) (hG := hG) none none

end spec

end Perennial
