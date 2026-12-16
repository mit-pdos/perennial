/-
The proof of `math/big.nat.bit`.
-/
module

public import Perennial.Spec.math.big.nat__bit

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

theorem math.big.nat.bit.wp_proof :
    math.big.nat.bit.spec (GF := GF) (hG := hG) := fun s ws dq i => by
  wp_start as Hs
  ihave %hl := ownSlice_len $$ Hs
  have hb := bitAt_word ws (i.toNat / 64) (i.toNat % 64) (by omega)
  rw [Nat.div_add_mod] at hb
  rw [hb]
  wp_auto
  have hj : (i / W64 64).toNat = i.toNat / 64 := by rw [BitVec.toNat_udiv]; rfl
  have hk : (i % W64 64).toNat = i.toNat % 64 := by rw [BitVec.toNat_umod]; rfl
  wp_if_destruct
  · rw [List.getElem?_eq_none (by rw [hl.1, ← hj]; word)]
    simp only [Option.getD_none, show uint.Z (W64 0) = 0 from rfl, bitAt, Int.zero_ediv, Int.zero_emod]
    iapply HΦ
    iframe
  have hj' : i.toNat / 64 < ws.length := by rw [hl.1, ← hj]; word
  rw [List.getElem?_eq_getElem hj']
  simp only [Option.getD_some, ← hk, ← word_bit]
  rw [ite_eq_left (by word)]
  wp_apply wp_load_slice_index s (sint.Z (i / W64 64)) ws dq ws[i.toNat / 64] (by word)
    $$ [Hs] as Hs
  · iframe; ipureintro
    rw [show (sint.Z (i / W64 64)).toNat = i.toNat / 64 by rw [← hj]; word]
    exact List.getElem?_eq_getElem hj'
  iapply HΦ
  iframe

end proof

end Perennial
