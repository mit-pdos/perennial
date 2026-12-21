/-
The proof of `math/big.Int.Append`.
-/
module

public import Perennial.Spec.math.big.Int__Append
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

theorem math.big.Int.Append.wp_proof
    (itoa : math.big.nat.itoa.spec (GF := GF) (hG := hG)) :
    math.big.Int.Append.spec (GF := GF) (hG := hG) := fun p x base domain buf bs =>
  math.big.wp_append p x base (itoa _ _ domain) buf bs (fun _ => domain.bounds)

end proof

end Perennial
