/-
The proof of `crypto.internal.rand.IsDefaultReader`.
-/
module

public import Perennial.Spec.crypto.internal.rand.IsDefaultReader

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : crypto.internal.rand.Assumptions]

theorem crypto.internal.rand.IsDefaultReader.wp_proof :
    crypto.internal.rand.IsDefaultReader.spec (GF := GF) (hG := hG) := by
  wp_start
  wp_auto
  have h : go.typeSetContains crypto.internal.rand.reader.ty
      crypto.internal.fips140.drbg.DefaultReader.ty = true := by
    go_type_set
  rw [h]
  iapply HΦ
  itrivial

end proof

end Perennial
