/-
The context `Background()` returns (`backgroundCtxVal`): the specs of its `Done` and
`Deadline` methods (promoted from the embedded `emptyCtx`; method-set wrappers, not functions of
the package's code), its `deadlineSpec`, and `parentCancelCtx(Background())`
(`wp_parentCancelCtx_background`: a second triple of `parentCancelCtx`, with the exact result,
proved from its code; `removeChild` and `propagateCancel` use it); and the same for the context
`TODO()` returns (`todoCtxVal`), which Go treats alike (`wp_todo_Done`, `wp_todo_Deadline`,
`wp_parentCancelCtx_todo`, `deadlineSpec_todo`).
-/
module

public import Perennial.Proof.context.Base

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace context

section wps
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : context.Assumptions]

open ContextDesc

/-! ### `Background()` -/

theorem wp_background_Done :
    {{ (True : IProp GF) }}
      (App (Val #(methods backgroundCtx.ty go!"Done" #(zero_val backgroundCtx))) (Val #()))
    {{ RET #chan.nil; True }} := by
  wp_start
  wp_method_call
  wp_auto
  iapply HΦ
  itrivial

theorem wp_background_Deadline :
    {{ (True : IProp GF) }}
      (App (Val #(methods backgroundCtx.ty go!"Deadline" #(zero_val backgroundCtx))) (Val #()))
    {{ RET (PairV #(zero_val time.Time) #false); True }} := by
  wp_start
  wp_method_call
  wp_auto
  iapply HΦ
  itrivial

theorem wp_parentCancelCtx_background :
    {{ isPkgInit (PROP := IProp GF) pkg_id.context }}
      (App (Val (@! context.parentCancelCtx)) (Val #(interface.ok backgroundCtxVal)))
    {{ RET (PairV #Loc.null #false); True }} := by
  wp_start
  ihave #Hi := isInit_access $$ Hpkg
  icases Hi with ⟨_, ⟨%closed, #Hclosed⟩, _⟩
  wp_alloc par as Hpar
  wp_auto
  wp_apply wp_background_Done
  by_cases h : chan.nil = closed
  · simp only [h, _root_.decide_true]
    wp_auto
    iapply HΦ; itrivial
  · simp only [h, _root_.decide_false]
    wp_auto
    iapply HΦ; itrivial

theorem deadlineSpec_background : ⊢ deadlineSpec (GF := GF) backgroundCtxVal none := by
  unfold deadlineSpec
  simp only [Option.getD]
  imodintro
  iintro %Φ - HΦ
  iapply wp_background_Deadline
  · itrivial
  inext; iintro -
  iapply HΦ $$ []
  itrivial

/-! ### `TODO()` -/

theorem wp_todo_Done :
    {{ (True : IProp GF) }}
      (App (Val #(methods todoCtx.ty go!"Done" #(zero_val todoCtx))) (Val #()))
    {{ RET #chan.nil; True }} := by
  wp_start
  wp_method_call
  wp_auto
  iapply HΦ
  itrivial

theorem wp_todo_Deadline :
    {{ (True : IProp GF) }}
      (App (Val #(methods todoCtx.ty go!"Deadline" #(zero_val todoCtx))) (Val #()))
    {{ RET (PairV #(zero_val time.Time) #false); True }} := by
  wp_start
  wp_method_call
  wp_auto
  iapply HΦ
  itrivial

theorem wp_parentCancelCtx_todo :
    {{ isPkgInit (PROP := IProp GF) pkg_id.context }}
      (App (Val (@! context.parentCancelCtx)) (Val #(interface.ok todoCtxVal)))
    {{ RET (PairV #Loc.null #false); True }} := by
  wp_start
  ihave #Hi := isInit_access $$ Hpkg
  icases Hi with ⟨_, ⟨%closed, #Hclosed⟩, _⟩
  wp_alloc par as Hpar
  wp_auto
  wp_apply wp_todo_Done
  by_cases h : chan.nil = closed
  · simp only [h, _root_.decide_true]
    wp_auto
    iapply HΦ; itrivial
  · simp only [h, _root_.decide_false]
    wp_auto
    iapply HΦ; itrivial

theorem deadlineSpec_todo : ⊢ deadlineSpec (GF := GF) todoCtxVal none := by
  unfold deadlineSpec
  simp only [Option.getD]
  imodintro
  iintro %Φ - HΦ
  iapply wp_todo_Deadline
  · itrivial
  inext; iintro -
  iapply HΦ $$ []
  itrivial

/-! ### Contexts that are never done (`nilDoneCtx`) -/

theorem nilDoneCtx_background : ⊢ nilDoneCtx (GF := GF) backgroundCtxVal := by
  unfold nilDoneCtx
  isplitl []
  · ipureintro; exact backgroundCtx_ne_stopCtx
  imodintro
  iintro %Φ HΦ
  iapply wp_background_Done
  · itrivial
  inext; iintro -; iexact HΦ

theorem nilDoneCtx_todo : ⊢ nilDoneCtx (GF := GF) todoCtxVal := by
  unfold nilDoneCtx
  isplitl []
  · ipureintro; exact todoCtx_ne_stopCtx
  imodintro
  iintro %Φ HΦ
  iapply wp_todo_Done
  · itrivial
  inext; iintro -; iexact HΦ

theorem isParentCtx_background : ⊢ isParentCtx (GF := GF) backgroundCtxVal := by
  iapply isParentCtx_nilDone
  iapply nilDoneCtx_background

theorem isParentCtx_todo : ⊢ isParentCtx (GF := GF) todoCtxVal := by
  iapply isParentCtx_nilDone
  iapply nilDoneCtx_todo

/-- `parentCancelCtx(parent)` for a context that is never done: `parent.Done()` is `nil`, so it
returns `(nil, false)`. -/
theorem wp_parentCancelCtx_nilDone (parent : GoInterfaceOk) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.context ∗ nilDoneCtx parent }}
      (App (Val (@! context.parentCancelCtx)) (Val #(interface.ok parent)))
    {{ RET (PairV #Loc.null #false); True }} := by
  wp_start as #Hnd
  ihave #Hi := isInit_access $$ Hpkg
  icases Hi with ⟨_, ⟨%closed, #Hclosed⟩, _⟩
  unfold nilDoneCtx
  icases Hnd with ⟨-, #HDone⟩
  wp_alloc par as Hpar
  wp_auto
  wp_apply HDone
  by_cases h : chan.nil = closed
  · simp only [h, _root_.decide_true]
    wp_auto
    iapply HΦ; itrivial
  · simp only [h, _root_.decide_false]
    wp_auto
    iapply HΦ; itrivial

end wps

end context

end Perennial
