/-
The proof of `math/big.stack.free`.
-/
module

public import Perennial.Spec.math.big.stack__free
public import Perennial.Spec.sync.Pool__Put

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

theorem math.big.stack.free.wp_proof
    (wp_Put : sync.Pool.Put.spec (GF := GF) (hG := hG)) :
    math.big.stack.free.spec (GF := GF) (hG := hG) := fun p n => by
  wp_start as Hp
  icases big_of_init $$ Hpkg with ⟨-, #Hpool, -⟩
  unfold ownStack
  icases Hp with ⟨%s, %ws, Hp, Hs, Hc, %he⟩
  ihave %hw := ownSlice_wf $$ Hs
  wp_auto
  rw [ite_eq_left (by word)]
  wp_auto
  icases ownSlice_slice_with_cap (W64 0) (W64 0) s.w' ws ⟨by decide, by decide, hw.1⟩
    $$ [$Hs $Hc] with ⟨-, Hr, Hrc⟩
  wp_apply wp_Put $$ [Hp Hr Hrc]
  · iframe #
    unfold stackElem ownStack
    iexists p
    isplitr
    · ipureintro; rfl
    iexists _, _
    iframe
    ipureintro
    exact (slice_prefix_len _ _).1
  iapply HΦ
  itrivial

end proof

end Perennial
