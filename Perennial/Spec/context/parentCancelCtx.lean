/-
`context.parentCancelCtx`'s spec.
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

/-- `parentCancelCtx(parent)` for a parent with any errors `X` (`isParentX`): it returns the parent's
innermost `*cancelCtx`, or `false` if the parent's Done channel is `closedchan`.

The postcondition in the `ok` case is persistent knowledge of the `*cancelCtx` (`isCancelCtxOfX`), not
`∃ c, ctx ↦ c`. The returned `*cancelCtx` is shared with every other user of the parent context (its
fields are protected by `ctx.mu` or are atomics), so full ownership of its points-to cannot be
returned.

(The cases of `Background()`, a `*cancelCtx` and a `*timerCtx` parent with an exact result, and of a
parent whose Done channel is known, are the shared lemmas `wp_parentCancelCtx_background`,
`wp_parentCancelCtx_self_of`, `wp_parentCancelCtx_timer_of` and `wp_parentCancelCtx_innerX_of`.) -/
abbrev context.parentCancelCtx.spec : Prop :=
  ∀ (X : CtxErrs GF) (T : IProp GF) (parent : GoInterfaceOk) (s : ContextDesc (IProp GF)),
    {{ isPkgInit (PROP := IProp GF) pkg_id.context ∗ isParentX X T parent s }}
      (App (Val (@! context.parentCancelCtx)) (Val #(interface.ok parent)))
    {{ (ctx : Loc) (ok : Bool), RET (PairV #ctx #ok);
        if ok then iprop(∃ (Pp : IProp GF) (Xp : CtxErrs GF),
          isCancelCtxOfX ctx s.Done_gn Pp Xp ∗ CtxErrs.sub Xp X ∗ □ (□ Pp -∗ s.PDone))
        else iprop(⌜ctx = Loc.null⌝) }}

end spec

end Perennial
