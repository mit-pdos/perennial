/-
`context.WithValue`'s spec.
-/
module

public import Perennial.Proof.context.CtxValue
public import Perennial.Proof.internal.reflectcore.Base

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

/-- `WithValue(parent, key, val)` for a non-nil `parent`, a non-nil `key` whose dynamic type is
comparable (`comparableN n key.ty = some true`, the model of `reflectlite`'s `Comparable`), and
any `val` (Go's three panics are excluded by these premises): it returns `&valueCtx{parent, key,
val}` as a `Context`, a new `*valueCtx` `q` whose three fields hold `parent`, `key` and `val`.
They are persistent (`↦□`): nothing in `context` writes a `valueCtx`'s fields, and the context
built on `q` answers as `ctxValue_valueCtx` says. -/
abbrev context.WithValue.spec : Prop :=
  ∀ (parent key : GoInterfaceOk) (v : GoInterface) (n : Nat),
  reflect.comparableN n key.ty = some true →
  {{ isPkgInit (PROP := IProp GF) pkg_id.context }}
    (App (App (App (Val (@! context.WithValue)) (Val #(GoInterface.ok parent)))
      (Val #(GoInterface.ok key))) (Val #v))
  {{ (q : Loc), RET #(interface.mkOk (go.GoType.PointerType context.valueCtx.ty) #q);
      vctxField q ↦□ (GoInterface.ok parent) ∗
      structFieldRef context.valueCtx go!"key" q ↦□ (GoInterface.ok key) ∗
      structFieldRef context.valueCtx go!"val" q ↦□ v }}

end spec

end Perennial
