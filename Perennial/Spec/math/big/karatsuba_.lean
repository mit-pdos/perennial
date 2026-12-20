/- Specification of `math/big.karatsuba`. -/
module

public import Perennial.Proof.math.big.LargeProduct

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

/-- Multiply equal-length inputs of at least 40 words into a double-width buffer. -/
abbrev math.big.karatsuba.spec : Prop :=
  ∀ N, math.big.equalProduct (GF := GF) (hG := hG) N

end spec

end Perennial
