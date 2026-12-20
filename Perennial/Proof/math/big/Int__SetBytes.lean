/-
The proof of `math/big.Int.SetBytes`.
-/
module

public import Perennial.Spec.math.big.Int__SetBytes
public import Perennial.Spec.math.big.nat__setBytes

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

theorem math.big.Int.SetBytes.wp_proof
    (wp_setBytes : math.big.nat.setBytes.spec (GF := GF) (hG := hG)) :
    math.big.Int.SetBytes.spec (GF := GF) (hG := hG) := fun p z b bs dq => by
  wp_start as ⟨Hp, Hb⟩
  unfold ownInt
  icases Hp with ⟨%a, %ws, Hp, Hs, Hc, -⟩
  wp_auto
  wp_method_call
  wp_auto
  wp_apply wp_setBytes _ ws b bs dq $$ [$Hs $Hc $Hb] as %r ⟨%vs, Hr, Hrc, Hb, %hv⟩
  iapply HΦ
  iframe Hb
  iexists _, vs
  iframe
  ipureintro
  exact ⟨hv.2.symm, hv.1, fun _ => rfl⟩

end proof

end Perennial
