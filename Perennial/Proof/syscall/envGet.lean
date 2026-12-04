/-
The proof of `syscall.envGet (its trusted model, the step `GetEnv`)`.
-/
module

public import Perennial.Spec.syscall.envGet

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : syscall.Assumptions]

theorem syscall.envGet.wp_proof :
    syscall.envGet.spec (GF := GF) (hG := hG) := fun key => by
  have hk : (#key : val) = LitV (LitString key) := congrFun (go.intoVal_unfold GoString) key
  have hv : (#(goEnv (GF := GF) key) : val) = LitV (LitString (goEnv (GF := GF) key)) :=
    congrFun (go.intoVal_unfold GoString) _
  rw [hk, hv]
  wp_start
  wp_apply wp_GetEnv
  iapply HΦ
  itrivial

end proof

end Perennial
