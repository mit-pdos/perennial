/-
The proof of `bytes.IndexByte`.
-/
module

public import Perennial.Spec.bytes.IndexByte
public import Perennial.Spec.internal.bytealg.IndexByte

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : bytes.Assumptions]

theorem bytes.IndexByte.wp_proof
    (wp_bytealg_IndexByte : internal.bytealg.IndexByte.spec (GF := GF) (hG := hG)) :
    bytes.IndexByte.spec (GF := GF) (hG := hG) := by
  intro s dq bs c
  wp_start as Hs
  wp_auto
  wp_apply wp_bytealg_IndexByte $$ [$Hs] as Hs
  iapply HΦ
  iexact Hs

end proof

end Perennial
