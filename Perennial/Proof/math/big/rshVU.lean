/-
The proof of `math/big.rshVU`.
-/
module

public import Perennial.Spec.math.big.rshVU
public import Perennial.Spec.math.big.rshVU_g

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

theorem math.big.rshVU.wp_proof
    (wp_rshVU_g : math.big.rshVU_g.spec (GF := GF) (hG := hG)) :
    math.big.rshVU.spec (GF := GF) (hG := hG) := fun z x a zs xs extra dq s hx hl hp hs ha => by
  wp_start as ⟨Hz, Ha⟩
  wp_auto
  wp_apply wp_rshVU_g z x a zs xs extra dq s hx hl hp hs ha $$ [$Hz $Ha] as %c H
  iapply HΦ
  iframe

end proof

end Perennial
