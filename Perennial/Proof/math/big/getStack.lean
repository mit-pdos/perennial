/-
The proof of `math/big.getStack`.
-/
module

public import Perennial.Spec.math.big.getStack
public import Perennial.Spec.sync.Pool__Get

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

theorem math.big.getStack.wp_proof
    (wp_Get : sync.Pool.Get.spec (GF := GF) (hG := hG)) :
    math.big.getStack.spec (GF := GF) (hG := hG) := by
  wp_start
  icases big_of_init $$ Hpkg with ⟨-, #Hpool, -⟩
  wp_auto
  wp_apply wp_Get $$ [] as %x ⟨Hx, -⟩
  · iframe #
  icases Hx with (Hx | %hnil)
  · unfold stackElem ownStack
    icases Hx with ⟨%p, %he, %s, %ws, Hp, Hs, Hc, %hn⟩
    subst x
    ihave %hp := typedPointsto_not_null $$ Hp
    wp_auto
    rw [decide_eq_false hp]
    wp_auto
    iapply HΦ
    iexists s, ws
    iframe
    ipureintro
    exact hn
  rw [hnil.2]
  wp_auto
  iapply HΦ
  unfold ownStack
  iexists zero_val stack, []
  iframe
  rw [show (zero_val stack).w' = slice.nil from rfl]
  isplitr
  · iapply ownSlice_nil
  isplitr
  · iapply ownSliceCap_nil
  ipureintro
  rfl

end proof

end Perennial
