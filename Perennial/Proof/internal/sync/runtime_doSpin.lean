/-
The proof of `internal/sync.runtime_doSpin`.
-/
module

public import Perennial.Spec.internal.sync.runtime_doSpin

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

theorem internal.sync.runtime_doSpin.wp_proof :
    internal.sync.runtime_doSpin.spec (GF := GF) (hG := hG) := by
  wp_start as #Hpkg
  iapply HΦ
  itrivial

end proof

end Perennial
