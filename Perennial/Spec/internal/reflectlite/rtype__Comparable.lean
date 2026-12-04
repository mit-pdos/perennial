/-
`internal.reflectlite.rtype.Comparable`'s spec.
-/
module

public import Perennial.Proof.internal.reflectlite.Base

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : internal.reflectlite.Assumptions]

/-- `t.Comparable()` of the `rtype` of a token (or any pointer-any) of `*T`: whether `T` is
comparable, `comparableN n T`, for any `n` at which it is defined. -/
abbrev internal.reflectlite.rtype.Comparable.spec : Prop :=
  ∀ (n : Nat) (T : go.GoType) (l : Loc) (b : Bool),
  reflect.comparableN n T = some b →
    {{ isPkgInit (PROP := IProp GF) pkg_id.internal.reflectlite }}
      (App (Val ((rtype.mk (interface.mkOk (go.PointerType T) #l)) @!! rtype.ty @!!
        go!"Comparable")) (Val #()))
    {{ RET #b; True }}

end spec

end Perennial
