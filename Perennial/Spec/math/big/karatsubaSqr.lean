/- Specification of `math/big.karatsubaSqr`. -/
module

public import Perennial.Proof.math.big.FixedSquare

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

/-- Square an input of at least 80 words into a buffer twice its length. -/
abbrev math.big.karatsubaSqr.spec : Prop :=
  ∀ N, math.big.equalSquare (GF := GF) (hG := hG) N

end spec

end Perennial
