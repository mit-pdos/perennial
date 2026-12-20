/- Specification of `math/big.nat.probablyPrimeMillerRabin`. -/
module

public import Perennial.Proof.math.big.MillerRabin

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

/-- Run strong probable-prime tests with the selected bases, optionally forcing the last base to two. -/
abbrev math.big.nat.probablyPrimeMillerRabin.spec : Prop :=
  math.big.millerRabinFor (GF := GF) (hG := hG) (fun _ => True)

end spec

end Perennial
