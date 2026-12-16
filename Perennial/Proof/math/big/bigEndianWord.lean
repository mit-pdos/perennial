/-
The proof of `math/big.bigEndianWord`.
-/
module

public import Perennial.Spec.math.big.bigEndianWord
public import Perennial.Spec.internal.byteorder.BEUint64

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

theorem math.big.bigEndianWord.wp_proof
    (wp_BEUint64 : internal.byteorder.BEUint64.spec (GF := GF) (hG := hG)) :
    math.big.bigEndianWord.spec (GF := GF) (hG := hG) := fun s bs dq hl => by
  wp_start as Hs
  wp_auto
  have h := wp_BEUint64 s bs [] dq hl
  rw [List.append_nil] at h
  wp_apply h $$ Hs as Hs
  iapply HΦ
  iframe
  ipureintro
  exact byteValue_decode bs hl

end proof

end Perennial
