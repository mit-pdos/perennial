/-
The proof of `context.parentCancelCtx`.
-/
module

public import Perennial.Spec.context.parentCancelCtx
public import Perennial.Spec.sync.atomic.Value__Load
public import Perennial.Proof.context.CancelCtxCells
public import Perennial.Proof.context.CtxValue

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

theorem context.parentCancelCtx.wp_proof
    (wp_VLoad : sync.atomic.Value.Load.spec (GF := GF) (hG := hG)) :
    context.parentCancelCtx.spec (GF := GF) (hG := hG) := fun X T parent s => by
  have wp_done_Load_known := wp_done_Load_knownX_of wp_VLoad
  wp_start as #Hpar
  ihave #Hpkg : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  ihave #Hi := isInit_access $$ Hpkg
  icases Hi with ⟨_, ⟨%closed, #Hclosed⟩, _⟩
  iunfold isParentX at Hpar
  icases Hpar with ⟨-, #HDone, -, -, #HI⟩
  iunfold doneSpec at HDone
  iunfold innerCancelCtxX at HI
  icases HI with ⟨%pc, %Pp, %Xp, #Hpv, #Hc, #Hs, #Hw⟩
  wp_auto
  wp_apply HDone as %done %γdone #Hdone
  by_cases h1 : done = closed
  · simp only [h1, _root_.decide_true]
    wp_auto
    wp_end
    simp only [Bool.false_eq_true, ↓reduceIte]
    ipureintro; trivial
  ihave #Hd := isContextDone_doneGn _ _ _ $$ Hdone
  ihave #Hch := isContextDone_is_chan _ _ _ $$ Hdone
  ihave %hnn := isChan_ne_nil _ _ $$ Hch
  rw [decide_eq_false h1]
  wp_auto
  rw [decide_eq_false hnn]
  wp_auto
  unfold cancelCtxKeyAny
  wp_apply ctxValue_Value parent _ _ $$ [$Hpv] as %w %hw
  subst hw
  wp_auto
  wp_apply wp_done_Load_known pc _ _ _ done $$ [$Hc $Hd]
  iapply HΦ
  simp only [↓reduceIte]
  iexists Pp, Xp
  iframe #

end proof

end Perennial
