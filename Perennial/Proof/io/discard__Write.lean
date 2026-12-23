/-
The proof of `(discard).Write`.
-/
module

public import Perennial.Spec.io.discard__Write

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : io.Assumptions]

theorem io.discard.Write.wp_proof :
    io.discard.Write.spec (GF := GF) (hG := hG) := by
  intro p
  wp_start
  wp_auto
  
  iapply HΦ
  itrivial

end proof

end Perennial
