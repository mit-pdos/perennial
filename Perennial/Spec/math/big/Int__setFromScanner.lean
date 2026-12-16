/- Specification of `math/big.Int.setFromScanner`. -/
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

/-- Require a complete input and signal failure by a nil result and false. -/
abbrev math.big.Int.setFromScanner.spec : Prop :=
  math.big.readInteger (GF := GF) (hG := hG) math.big.ordinaryRadix

end spec

end Perennial
