/- Specification of `math/big.nat.sqrt`. -/
module

public import Perennial.Proof.math.big.MagnitudeRoot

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

/-- Compute the floor square root by Newton iteration. -/
abbrev math.big.nat.sqrt.spec : Prop :=
  math.big.magnitudeRoot (GF := GF) (hG := hG)

end spec

end Perennial
