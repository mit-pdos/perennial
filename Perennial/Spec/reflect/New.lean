/-
`reflect.New`'s spec.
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

/-- `New(typ)` for the `Type` of `T` (`rtype.mk (go.tok T)` in the interface `Type`): the
direct `Value` of kind `Pointer` (22) holding `any(p)` for a new variable `p : *T` holding the
zero `T` (`reflPtr`). -/
abbrev reflect.New.spec : Prop :=
  ∀ {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V] {T : go.GoType}
    [IntoValTyped (GF := GF) V T],
    {{ isPkgInit (PROP := IProp GF) pkg_id.reflect }}
      (App (Val (@! New)) (Val #(interface.mkOk rtype.ty #(rtype.mk (go.tok T)))))
    {{ (p : Loc), RET #(Value.mk (go.tok (go.PointerType T))
        (interface.mkOk (go.PointerType T) #p) (W64 22)); p ↦ zero_val V }}

end spec

end Perennial
