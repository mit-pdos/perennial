/-
The proof of `internal/sync.runtime_nanotime`.
-/
module

public import Perennial.Spec.internal.sync.runtime_nanotime
public import Perennial.Spec.internal.gomodel.ChooseUint64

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

theorem internal.sync.runtime_nanotime.wp_proof
    (wp_ChooseUint64 : internal.gomodel.ChooseUint64.spec (GF := GF) (hG := hG)) :
    internal.sync.runtime_nanotime.spec (GF := GF) (hG := hG) := by
  wp_start as #Hpkg
  wp_auto
  wp_apply wp_ChooseUint64 as %x _
  iapply HΦ
  itrivial

end proof

end Perennial
