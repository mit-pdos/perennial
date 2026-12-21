/-
The proof of `math/big.(*Int).Bits`.
-/
module

public import Perennial.Spec.math.big.Int__Bits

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

theorem math.big.Int.Bits.wp_proof :
    math.big.Int.Bits.spec (GF := GF) (hG := hG) := fun p z => by
  wp_start as H
  unfold ownInt
  icases H with ⟨%x, %ws, Hp, Hws, Hcap, %Hz, %Hnorm⟩
  wp_auto
  iapply HΦ
  iexists x, ws
  iframe
  ipureintro
  exact ⟨rfl, Hz, Hnorm⟩

end proof

end Perennial
