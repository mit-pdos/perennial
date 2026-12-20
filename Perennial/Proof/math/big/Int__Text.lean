/-
The proof of `math/big.Int.Text`.
-/
module

public import Perennial.Spec.math.big.Int__Text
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

theorem math.big.Int.Text.wp_proof
    (itoa : math.big.nat.itoa.spec (GF := GF) (hG := hG)) :
    math.big.Int.Text.spec (GF := GF) (hG := hG) := fun p x base domain =>
  math.big.wp_text p x base (itoa _ _ domain) (fun _ => domain.bounds)

end proof

end Perennial
