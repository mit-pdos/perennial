/-
The proof of `internal.testlog.Logger`.
-/
module

public import Perennial.Spec.internal.testlog.Logger
public import Perennial.Spec.sync.atomic.Pointer__Load

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : internal.testlog.Assumptions]

theorem internal.testlog.Logger.wp_proof
    (wp_Load : sync.atomic.Pointer.Load.spec (GF := GF) (hG := hG)) :
    internal.testlog.Logger.spec (GF := GF) (hG := hG) := by
  wp_start as #Hpkg
  ihave #Hi := internal.testlog.isInit_access $$ Hpkg
  icases Hi with ⟨-, #Hlog⟩
  wp_auto
  wp_apply_core wp_Load (T' := internal.testlog.Interface) internal.testlog.Interface.ty _
    DFrac.discard $$ [] [-]
  · iPkgInit
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  inext
  iexists null
  iframe Hlog
  iintro _
  imod Hmask with _
  imodintro
  wp_auto
  iapply HΦ
  itrivial

end proof

end Perennial
