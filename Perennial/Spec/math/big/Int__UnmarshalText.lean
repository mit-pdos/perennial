/- Specification of `math/big.Int.UnmarshalText`. -/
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

/-- Parse a complete base-zero integer and preserve the input bytes. -/
abbrev math.big.Int.UnmarshalText.spec : Prop :=
  math.big.unmarshalText (GF := GF) (hG := hG) math.big.ordinaryRadix

end spec

end Perennial
