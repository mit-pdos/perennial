/- The proof of `math/big.Int.UnmarshalJSON`. -/
module

public import Perennial.Spec.math.big.Int__UnmarshalJSON
public import Perennial.Spec.math.big.Int__UnmarshalText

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

theorem math.big.Int.UnmarshalJSON.wp_proof
    (wp_UnmarshalText : math.big.Int.UnmarshalText.spec (GF := GF) (hG := hG)) :
    math.big.Int.UnmarshalJSON.spec (GF := GF) (hG := hG) :=
  math.big.wp_unmarshalJSON (allowed := math.big.ordinaryRadix) wp_UnmarshalText

end proof

end Perennial
