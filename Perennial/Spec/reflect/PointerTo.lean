/-
`reflect.PointerTo`'s spec.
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

/-- `PointerTo(t)` for the `Type` of `T`: the `Type` of `*T`. -/
abbrev reflect.PointerTo.spec : Prop :=
  ∀ (T : go.GoType),
    {{ isPkgInit (PROP := IProp GF) pkg_id.reflect }}
      (App (Val (@! PointerTo)) (Val #(interface.mkOk rtype.ty #(rtype.mk (go.tok T)))))
    {{ RET #(interface.mkOk rtype.ty #(rtype.mk (go.tok (go.PointerType T)))); True }}

end spec

end Perennial
