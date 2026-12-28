/-
`context.cancelCtx.propagateCancel`'s spec.
-/
module

public import Perennial.Proof.context.Base

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : context.Assumptions]

/-- `c.propagateCancel(parent, child)`: sets `c`'s `Context` field to `parent` (and registers
`child` with the parent, or cancels it). Three cases (the triples for the kinds of parents the
constructors have are derived from this one in `PropagateCancel.lean`, and are in `Results.lean`):
* `parent` is never done (`nilDoneCtx`: `Background()`, `TODO()`, a `*valueCtx` chain over one),
  any `child`: `Done()` is `nil`, so `propagateCancel` returns at once, and the child is not looked
  at.
* `parent` is a parent with the errors `X` (`isParentX`, described by `s`), and the child's
  `cancel(false, err, cause)` needs a typed error of `X`, a cause of `X` and `□ s.PDone`
  (`childCancelSpecX X s.PDone`): the child is canceled at once, with the parent's `Err()` and
  `Cause`, if the parent is done, and is otherwise added to the `children` of the `*cancelCtx` that
  `parentCancelCtx(parent)` finds (`isParentX`'s `"#HInner"`; the branches for other parents are not
  reached). The parent's `Err()` borrows `T`.
* `parent` is of unknown type (`isForeignParentX`), and the child's `cancel` as above: the child is
  canceled at once if the parent is done; otherwise, if `parentCancelCtx(parent)` finds a `*cancelCtx`,
  it is added to its `children`, and if not, a goroutine waits for the parent's `Done()`, and then
  cancels the child, or for the child's (`childDoneSpec`). -/
abbrev context.cancelCtx.propagateCancel.spec : Prop :=
  ∀ (c : Loc) (parent : GoInterfaceOk) (k : GoInterface) (T : IProp GF)
      [SafeMapKey (GF := GF) context.canceler.ty k],
    {{ isPkgInit (PROP := IProp GF) pkg_id.context ∗
        ctxField c ↦ (interface.nil : GoInterface) ∗ T ∗
        (nilDoneCtx parent ∨
         (∃ (X : CtxErrs GF) (s : ContextDesc (IProp GF)),
            isParentX X T parent s ∗ childCancelSpecX X s.PDone k) ∨
         (∃ (X : CtxErrs GF) (s : ContextDesc (IProp GF)),
            isForeignParentX X parent s ∗ childCancelSpecX X s.PDone k ∗ childDoneSpec k)) }}
      (App (App (Val (c @!! go.GoType.PointerType context.cancelCtx.ty @!! go!"propagateCancel"))
        (Val #(interface.ok parent)))
        (Val #k))
    {{ RET #(); ctxField c ↦ (interface.ok parent : GoInterface) ∗ T }}

end spec

end Perennial
