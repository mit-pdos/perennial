/-
The proof of `math/rand.Rand.Uint32`.
-/
module

public import Perennial.Spec.math.rand.Rand__Uint32
public import Perennial.Spec.math.rand.rngSource__Int63

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : math.rand.Assumptions]

theorem math.rand.Rand.Uint32.wp_proof
    (wp_Int63 : math.rand.rngSource.Int63.spec (GF := GF) (hG := hG)) :
    math.rand.Rand.Uint32.spec (GF := GF) (hG := hG) := fun r => by
  wp_start as Hr
  iunfold math.rand.ownLocalRand at Hr
  icases Hr with ⟨%v, %p, #Hr, %Hp, Hsrc⟩
  wp_auto
  wp_method_call
  wp_auto
  ihave #Hv := Hr
  iStructNamed Hv
  wp_auto
  simp only [Hp, interface.mkOk]
  wp_apply wp_Int63 $$ Hsrc as %x ⟨Hsrc, -⟩
  iapply HΦ
  iunfold math.rand.ownLocalRand
  iexists v, p
  iframe
  iframe Hr
  ipureintro; exact Hp

end proof

end Perennial
