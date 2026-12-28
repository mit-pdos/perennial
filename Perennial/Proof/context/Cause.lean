/-
The proof of `context.Cause`: `wp_CauseX_of` (`CauseX.lean`) at the context errors.
-/
module

public import Perennial.Spec.context.Cause
public import Perennial.Proof.context.CauseX
public import Perennial.Spec.sync.Mutex__Lock
public import Perennial.Spec.sync.Mutex__Unlock

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : context.Assumptions]

theorem context.Cause.wp_proof
    (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG)) :
    context.Cause.spec (GF := GF) (hG := hG) := fun ctx ctx_desc => by
  iintro %Φ ⟨#Hpkg, #Hctx⟩ HΦ
  ihave #HX := isContextX_isContext _ _ $$ Hctx
  ihave #HErr := isContextX_errSpecX _ iprop(True) _ _ $$ HX
  iunfold isContextX at HX
  icases HX with ⟨-, #HPar⟩
  iunfold isParentX at HPar
  icases HPar with ⟨-, -, -, -, #HInner⟩
  iapply wp_CauseX_of wp_Lock wp_Unlock _ iprop(True) ctx ctx_desc $$ [$Hpkg $HErr $HInner]
  inext
  iintro %e -
  iapply HΦ
  itrivial

end proof

end Perennial
