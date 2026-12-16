/- Specification of `math/big.nat.div`. -/
module

public import Perennial.Proof.math.big.MagnitudeDivision
public import Perennial.Proof.math.big.Vector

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

/-- Divide normalized magnitudes. -/
abbrev math.big.nat.div.spec : Prop :=
  math.big.magnitudeDiv (GF := GF) (hG := hG)

end spec

end Perennial
