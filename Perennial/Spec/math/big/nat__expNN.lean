/- Specification of `math/big.nat.expNN`. -/
module

public import Perennial.Proof.math.big.MagnitudePower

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

/-- Exponentiation with an optional modulus. -/
abbrev math.big.nat.expNN.spec : Prop :=
  math.big.magnitudePowerFor (GF := GF) (hG := hG) (fun _ => True)

end spec

end Perennial
