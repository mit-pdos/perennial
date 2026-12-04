/-
`reflect.typeTok`'s spec.
-/
module

public import Perennial.Proof.reflect.Base

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : reflect.Assumptions]

/-- `typeTok(typ)` of the `Type` of `T` (`rtype.mk (go.tok T)` in the interface `Type`, real's
`typ.(*rtype)` succeeding): the token of `T`. -/
abbrev reflect.typeTok.spec : Prop :=
  ∀ (T : go.GoType),
    {{ isPkgInit (PROP := IProp GF) pkg_id.reflect }}
      (App (Val (@! typeTok)) (Val #(interface.mkOk rtype.ty #(rtype.mk (go.tok T)))))
    {{ RET #(go.tok T); True }}

end spec

end Perennial
