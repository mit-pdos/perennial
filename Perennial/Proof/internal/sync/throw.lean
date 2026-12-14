/-
The proof of `internal/sync.throw`.
-/
module

public import Perennial.Spec.internal.sync.throw
public import Perennial.Spec.internal.gomodel.Exit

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

theorem internal.sync.throw.wp_proof
    (wp_Exit : internal.gomodel.Exit.spec (GF := GF) (hG := hG)) :
    internal.sync.throw.spec (GF := GF) (hG := hG) := by
  intro s
  wp_start as #Hpkg
  wp_apply wp_Exit as Hf
  iexfalso
  iexact Hf

end proof

end Perennial
