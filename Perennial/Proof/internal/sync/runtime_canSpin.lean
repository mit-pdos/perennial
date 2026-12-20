/-
The proof of `internal/sync.runtime_canSpin`.
-/
module

public import Perennial.Spec.internal.sync.runtime_canSpin
public import Perennial.Spec.internal.gomodel.Choose

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std OFE Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : internal.sync.Assumptions]

open internal.sync

theorem internal.sync.runtime_canSpin.wp_proof
    (wp_Choose : internal.gomodel.Choose.spec (GF := GF) (hG := hG)) :
    internal.sync.runtime_canSpin.spec (GF := GF) (hG := hG) := by
  intro i
  wp_start as #Hpkg
  wp_auto
  wp_apply wp_Choose as %b _
  iapply HΦ
  itrivial

end proof

end Perennial
