/-
`reflect.tokIdent`'s spec.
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

/-- `tokIdent(t)` of the token of a type `T` that `go.identByName` holds of (a defined type
without type arguments, or a pointer to one): `true`. (Its other cases, `any` and unnamed
pointer, slice and array types of such elements, have no spec yet.) -/
abbrev reflect.tokIdent.spec : Prop :=
  ∀ (T : go.GoType), go.identByName T = true →
    {{ isPkgInit (PROP := IProp GF) pkg_id.reflect }}
      (App (Val (@! tokIdent)) (Val #(go.tok T)))
    {{ RET #true; True }}

end spec

end Perennial
