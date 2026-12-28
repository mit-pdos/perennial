/-
The triples of `(*cancelCtx).propagateCancel` for the kinds of parents the constructors have, from
`context.cancelCtx.propagateCancel.spec` (a hypothesis; `Results.lean` has them under their old
names, without it).
-/
module

public import Perennial.Proof.context.Base
public import Perennial.Proof.context.BackgroundCtx
public import Perennial.Spec.context.cancelCtx__propagateCancel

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

/-- `c.propagateCancel(parent, child)` for a parent that is never done (`nilDoneCtx`) and any
`child`: `parent.Done()` is `nil`, so it only sets `c`'s `Context` field. -/
theorem wp_propagateCancel_nilDone_of
    (wp_propagateCancel : context.cancelCtx.propagateCancel.spec (GF := GF) (hG := hG))
    (c : Loc) (parent : GoInterfaceOk) (k : GoInterface)
    [SafeMapKey (GF := GF) context.canceler.ty k] :
    {{ isPkgInit (PROP := IProp GF) pkg_id.context ∗
        ctxField c ↦ (interface.nil : GoInterface) ∗ nilDoneCtx parent }}
      (App (App (Val (c @!! go.GoType.PointerType context.cancelCtx.ty @!! go!"propagateCancel"))
        (Val #(interface.ok parent)))
        (Val #k))
    {{ RET #(); ctxField c ↦ (interface.ok parent : GoInterface) }} := by
  iintro %Φ ⟨#Hpkg, Hf, #Hnd⟩ HΦ
  iapply wp_propagateCancel c parent k iprop(True) $$ [Hf]
  · isplitl []
    · iexact Hpkg
    isplitl [Hf]
    · iexact Hf
    isplitl []
    · itrivial
    ileft
    iexact Hnd
  inext
  iintro ⟨Hf, -⟩
  iapply HΦ $$ Hf

/-- `c.propagateCancel(Background(), child)` for any `child`: the parent is never canceled
(`Done()` is `nil`), and the child is not looked at (a `*timerCtx` registers itself as the child
of its `cancelCtx`, `WithDeadlineBackground.lean`). -/
theorem wp_propagateCancel_background_any_of
    (wp_propagateCancel : context.cancelCtx.propagateCancel.spec (GF := GF) (hG := hG))
    (c : Loc) (k : GoInterface) [SafeMapKey (GF := GF) context.canceler.ty k] :
    {{ isPkgInit (PROP := IProp GF) pkg_id.context ∗
        ctxField c ↦ (interface.nil : GoInterface) }}
      (App (App (Val (c @!! go.GoType.PointerType context.cancelCtx.ty @!! go!"propagateCancel"))
        (Val #(interface.ok backgroundCtxVal)))
        (Val #k))
    {{ RET #(); ctxField c ↦ (interface.ok backgroundCtxVal : GoInterface) }} := by
  iintro %Φ ⟨#Hpkg, Hf⟩ HΦ
  iapply wp_propagateCancel_nilDone_of wp_propagateCancel c backgroundCtxVal k $$ [$Hpkg $Hf] HΦ
  iapply nilDoneCtx_background

/-- `c.propagateCancel(TODO(), child)` for any `child`: as for `Background()`, the parent is never
canceled (`Done()` is `nil`), and the child is not looked at. -/
theorem wp_propagateCancel_todo_any_of
    (wp_propagateCancel : context.cancelCtx.propagateCancel.spec (GF := GF) (hG := hG))
    (c : Loc) (k : GoInterface) [SafeMapKey (GF := GF) context.canceler.ty k] :
    {{ isPkgInit (PROP := IProp GF) pkg_id.context ∗
        ctxField c ↦ (interface.nil : GoInterface) }}
      (App (App (Val (c @!! go.GoType.PointerType context.cancelCtx.ty @!! go!"propagateCancel"))
        (Val #(interface.ok todoCtxVal)))
        (Val #k))
    {{ RET #(); ctxField c ↦ (interface.ok todoCtxVal : GoInterface) }} := by
  iintro %Φ ⟨#Hpkg, Hf⟩ HΦ
  iapply wp_propagateCancel_nilDone_of wp_propagateCancel c todoCtxVal k $$ [$Hpkg $Hf] HΦ
  iapply nilDoneCtx_todo

/-- `c.propagateCancel(TODO(), c)`: `wp_propagateCancel_todo_any_of` with `c` as the child. -/
theorem wp_propagateCancel_todo_of
    (wp_propagateCancel : context.cancelCtx.propagateCancel.spec (GF := GF) (hG := hG))
    (c : Loc) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.context ∗
        ctxField c ↦ (interface.nil : GoInterface) }}
      (App (App (Val (c @!! go.GoType.PointerType context.cancelCtx.ty @!! go!"propagateCancel"))
        (Val #(interface.ok todoCtxVal)))
        (Val #(interface.mkOk (go.GoType.PointerType context.cancelCtx.ty) #c)))
    {{ RET #(); ctxField c ↦ (interface.ok todoCtxVal : GoInterface) }} :=
  wp_propagateCancel_todo_any_of wp_propagateCancel c _

/-- `c.propagateCancel(Background(), c)`: `wp_propagateCancel_background_any_of` with `c` as the
child. -/
theorem wp_propagateCancel_background_of
    (wp_propagateCancel : context.cancelCtx.propagateCancel.spec (GF := GF) (hG := hG))
    (c : Loc) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.context ∗
        ctxField c ↦ (interface.nil : GoInterface) }}
      (App (App (Val (c @!! go.GoType.PointerType context.cancelCtx.ty @!! go!"propagateCancel"))
        (Val #(interface.ok backgroundCtxVal)))
        (Val #(interface.mkOk (go.GoType.PointerType context.cancelCtx.ty) #c)))
    {{ RET #(); ctxField c ↦ (interface.ok backgroundCtxVal : GoInterface) }} :=
  wp_propagateCancel_background_any_of wp_propagateCancel c _

/-- `c.propagateCancel(parent, child)` for any context `parent` (`isContext`, described by `s`)
and a child whose `cancel(false, err, cause)` needs a typed error and `□ s.PDone`
(`childCancelSpec s.PDone`): the child is canceled at once if the parent is done, and is
otherwise added to the `children` of the `*cancelCtx` that `parentCancelCtx(parent)` finds, whose
Done proposition gives `s.PDone` (`"#HParentCC"`; the branches for other parents are not
reached). -/
theorem wp_propagateCancel_ctx_of
    (wp_propagateCancel : context.cancelCtx.propagateCancel.spec (GF := GF) (hG := hG))
    (c : Loc) (parent : GoInterfaceOk) (s : ContextDesc (IProp GF))
    (k : GoInterface) [SafeMapKey (GF := GF) context.canceler.ty k] :
    {{ isPkgInit (PROP := IProp GF) pkg_id.context ∗
        ctxField c ↦ (interface.nil : GoInterface) ∗ isContext parent s ∗
        childCancelSpec s.PDone k }}
      (App (App (Val (c @!! go.GoType.PointerType context.cancelCtx.ty @!! go!"propagateCancel"))
        (Val #(interface.ok parent)))
        (Val #k))
    {{ RET #(); ctxField c ↦ (interface.ok parent : GoInterface) }} := by
  iintro %Φ ⟨#Hpkg, Hf, #Hctx, #Hk⟩ HΦ
  ihave #HX := isContextX_isContext _ _ $$ Hctx
  ihave #Hpar := isContextX_isParentX _ iprop(True) _ _ $$ HX
  ihave #Hk' := childCancelSpec_X (CtxErrs.std (fun _ => True)) s.PDone k $$ [] Hk
  · iapply CtxErrs.sub_refl
  iapply wp_propagateCancel c parent k iprop(True) $$ [Hf]
  · isplitl []
    · iexact Hpkg
    isplitl [Hf]
    · iexact Hf
    isplitl []
    · itrivial
    iright; ileft
    iexists CtxErrs.std (fun _ => True), s
    iframe #
  inext
  iintro ⟨Hf, -⟩
  iapply HΦ $$ Hf

/-- `wp_propagateCancel_ctx_of` for a child whose `cancel(false, err, cause)` needs nothing but a
typed error (`childCancelSpec True`). -/
theorem wp_propagateCancel_any_of
    (wp_propagateCancel : context.cancelCtx.propagateCancel.spec (GF := GF) (hG := hG))
    (c : Loc) (parent : GoInterfaceOk) (s : ContextDesc (IProp GF))
    (k : GoInterface) [SafeMapKey (GF := GF) context.canceler.ty k] :
    {{ isPkgInit (PROP := IProp GF) pkg_id.context ∗
        ctxField c ↦ (interface.nil : GoInterface) ∗ isContext parent s ∗
        childCancelSpec iprop(True) k }}
      (App (App (Val (c @!! go.GoType.PointerType context.cancelCtx.ty @!! go!"propagateCancel"))
        (Val #(interface.ok parent)))
        (Val #k))
    {{ RET #(); ctxField c ↦ (interface.ok parent : GoInterface) }} := by
  iintro %Φ ⟨#Hpkg, Hf, #Hctx, #Hk⟩ HΦ
  ihave #Hk' := childCancelSpec_true s.PDone k $$ Hk
  iapply wp_propagateCancel_ctx_of wp_propagateCancel c parent s k $$ [$Hpkg $Hf $Hctx $Hk'] HΦ

end wps

end context

end Perennial
