/- Specification of `math/big.nat.scan`. -/
module

public import Perennial.Proof.math.big.ScanInteger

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

/-- Scan integer digits in a base other than 2, 4 or 16. -/
abbrev math.big.nat.scan.spec : Prop :=
  math.big.scanMagnitude (GF := GF) (hG := hG) math.big.ordinaryRadix

end spec

end Perennial
