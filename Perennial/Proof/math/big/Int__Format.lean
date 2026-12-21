/- The proof of `math/big.Int.Format`. -/
module

public import Perennial.Spec.math.big.Int__Format
public import Perennial.Spec.math.big.nat__itoa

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

theorem math.big.Int.Format.wp_proof
    (wp_writeMultiple : math.big.writeMultiple.spec (GF := GF) (hG := hG))
    (wp_Fprintf : fmt.Fprintf.spec (GF := GF) (hG := hG))
    (wp_Fprint : fmt.Fprint.spec (GF := GF) (hG := hG))
    (wp_itoa : math.big.nat.itoa.spec (GF := GF) (hG := hG)) :
    math.big.Int.Format.spec (GF := GF) (hG := hG) := fun p x r ch domain =>
  math.big.wp_format wp_writeMultiple wp_Fprintf wp_Fprint p x r ch (wp_itoa _ _ domain)

end proof

end Perennial
