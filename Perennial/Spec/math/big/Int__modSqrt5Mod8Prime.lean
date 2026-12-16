/- Specification of `math/big.Int.modSqrt5Mod8Prime`. -/
module

public import Perennial.Proof.math.big.DirectRoots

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

/-- Compute the candidate root using the formula for primes congruent to 5 modulo 8. -/
abbrev math.big.Int.modSqrt5Mod8Prime.spec : Prop :=
  math.big.root5For (GF := GF) (hG := hG) (fun _ => True)

end spec

end Perennial
