/-
The proof of `sync.(*Mutex).Unlock`.
-/
module

public import Perennial.Spec.sync.Mutex__Unlock
public import Perennial.Spec.internal.sync.Mutex__Unlock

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
variable [package_sem : sync.Assumptions]

theorem sync.Mutex.Unlock.wp_proof
    (wp_Unlock : internal.sync.Mutex.Unlock.spec (GF := GF) (hG := hG)) :
    sync.Mutex.Unlock.spec (GF := GF) (hG := hG) := by
  intro γ m R
  wp_start as ⟨#His, Hlocked, HR⟩
  simp only [isMutex_unseal, isMutexDef, ownMutex_unseal, ownMutexDef]
  wp_auto
  wp_apply wp_Unlock $$ [$His $Hlocked $HR]
  iapply HΦ
  itrivial

end proof

end Perennial
