/-
The proof of `math/big.Int.MarshalJSON`.
-/
module

public import Perennial.Spec.math.big.Int__MarshalJSON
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

theorem math.big.Int.MarshalJSON.wp_proof
    (itoa : math.big.nat.itoa.spec (GF := GF) (hG := hG)) :
    math.big.Int.MarshalJSON.spec (GF := GF) (hG := hG) := fun p x small =>
  math.big.wp_marshalJSON p x (itoa _ _ (.inr ⟨by decide, .inl small⟩))

end proof

end Perennial
