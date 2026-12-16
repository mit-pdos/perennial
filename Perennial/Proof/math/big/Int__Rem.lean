/- The proof of `math/big.Int.Rem`. -/
module

public import Perennial.Spec.math.big.Int__Rem
public import Perennial.Proof.math.big.TruncatedDivision
public import Perennial.Spec.math.big.nat__div

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : math.big.Assumptions]

theorem math.big.Int.Rem.wp_proof
    (wp_div : math.big.nat.div.spec (GF := GF) (hG := hG)) :
    math.big.Int.Rem.spec (GF := GF) (hG := hG) :=
  math.big.wp_remainder wp_div

end proof

end Perennial
