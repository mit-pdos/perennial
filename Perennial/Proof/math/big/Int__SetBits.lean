/-
The proof of `math/big.Int.SetBits`.
-/
module

public import Perennial.Spec.math.big.Int__SetBits
public import Perennial.Proof.math.big.Normalize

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

theorem math.big.Int.SetBits.wp_proof
    (wp_norm : math.big.nat.norm.spec (GF := GF) (hG := hG)) :
    math.big.Int.SetBits.spec (GF := GF) (hG := hG) := fun p z s ws => by
  wp_start as ⟨Hp, Hs, Hc⟩
  unfold ownInt
  icases Hp with ⟨%a, %vs, Hp, -⟩
  wp_auto
  wp_apply math.big.wp_norm_owned wp_norm $$ [$Hs $Hc] as %r ⟨%ys, Hr, Hrc, %hy⟩
  iapply HΦ
  iexists _, ys
  iframe
  ipureintro
  exact ⟨rfl, hy⟩

end proof

end Perennial
