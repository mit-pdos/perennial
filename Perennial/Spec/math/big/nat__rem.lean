/- Specification of `math/big.nat.rem`. -/
module

public import Perennial.Proof.math.big.ScratchDivision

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

/-- Remainder with a nonzero divisor. -/
abbrev math.big.nat.rem.spec : Prop :=
  math.big.magnitudeRem (GF := GF) (hG := hG)

end spec

end Perennial
