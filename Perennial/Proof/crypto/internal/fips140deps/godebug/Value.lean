/-
The proof of `crypto.internal.fips140deps.godebug.Value`, over its trusted model.
-/
module

public import Perennial.Spec.crypto.internal.fips140deps.godebug.Value

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : crypto.internal.fips140deps.godebug.Assumptions]

theorem crypto.internal.fips140deps.godebug.Value.wp_proof :
    crypto.internal.fips140deps.godebug.Value.spec (GF := GF) (hG := hG) := by
  wp_start
  wp_apply wp_ArbitraryInt as %x -
  wp_if_destruct
  all_goals (iapply HΦ; ipureintro; simp)

end proof

end Perennial
