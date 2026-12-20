/-
The proof of `math/big.msb64`.
-/
module

public import Perennial.Spec.math.big.msb64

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

theorem math.big.msb64.wp_proof :
    math.big.msb64.spec (GF := GF) (hG := hG) := by
  intro s ws dq
  wp_start as Hs
  ihave %Hlen := ownSlice_len _ _ _ $$ Hs
  wp_auto
  wp_if_destruct
  · have nil : ws = [] := List.eq_nil_of_length_eq_zero (by word)
    subst ws
    simp only [List.getLast?_nil,Option.getD_none]
    iapply HΦ $$ Hs
  have pos : 0 < ws.length := by word
  let k := s.len - W64 1
  have idx : 0 ≤ sint.Z k ∧ sint.Z k < sint.Z s.len := by word
  rw [ite_eq_left idx]
  have h : ws.length-1 < ws.length := by omega
  wp_apply wp_load_slice_index s (sint.Z k) ws dq ws[ws.length-1] idx.1 $$ [Hs] as Hs
  · iframe; ipureintro
    rw [show (sint.Z k).toNat = ws.length-1 by word]; exact List.getElem?_eq_getElem h
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem h]
  simp only [Option.getD_some]
  iapply HΦ $$ Hs

end proof

end Perennial
