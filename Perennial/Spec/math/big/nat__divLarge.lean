/- Specification of `math/big.nat.divLarge`. -/
module

public import Perennial.Proof.math.big.LargeDivision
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

/-- Division by a normalized multiword divisor. -/
abbrev math.big.nat.divLarge.spec : Prop :=
  math.big.largeDivision (GF := GF) (hG := hG)

end spec

end Perennial
