/-
The proof of `math/big.stack.restore`.
-/
module

public import Perennial.Spec.math.big.stack__restore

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

theorem math.big.stack.restore.wp_proof :
    math.big.stack.restore.spec (GF := GF) (hG := hG) := fun p s k hk hn hc => by
  wp_start as Hp
  wp_auto
  rw [ite_eq_left (by word)]
  wp_auto
  iapply HΦ
  iframe

end proof

end Perennial
