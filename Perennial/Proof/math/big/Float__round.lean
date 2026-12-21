/- Proof of math/big.Float.round. -/
module

public import Perennial.Spec.math.big.Float__round
public import Perennial.Spec.math.big.nat__bit
public import Perennial.Spec.math.big.nat__sticky
public import Perennial.Spec.math.big.makeAcc
public import Perennial.Spec.math.big.addVW
public import Perennial.Spec.math.big.rshVU
public import Perennial.Proof.math.big.ExactRounding
public import Perennial.Proof.math.big.RoundSignificand

@[expose] public section

noncomputable section

namespace Perennial

open math.big
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : math.big.Assumptions]

theorem math.big.Float.round.wp_proof
    (bit : math.big.nat.bit.spec (GF := GF) (hG := hG))
    (sticky : math.big.nat.sticky.spec (GF := GF) (hG := hG))
    (acc : math.big.makeAcc.spec (GF := GF) (hG := hG))
    (add : math.big.addVW.spec (GF := GF) (hG := hG))
    (shr : math.big.rshVU.spec (GF := GF) (hG := hG)) :
    math.big.Float.round.spec (GF := GF) (hG := hG) := ⟨wp_exactRound bit sticky, wp_roundSignificand bit sticky acc add shr⟩

end proof

end Perennial
