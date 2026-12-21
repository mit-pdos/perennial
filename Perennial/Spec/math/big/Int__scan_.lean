/- Specification of `math/big.Int.scan`. -/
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

/-- Scan the optional sign and magnitude, recording the number of bytes consumed. -/
abbrev math.big.Int.scan.spec : Prop :=
  math.big.scanInteger (GF := GF) (hG := hG) math.big.ordinaryRadix

end spec

end Perennial
