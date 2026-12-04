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
without type arguments, or a pointer to one), or of an unnamed slice type `[]E` of such an `E`
(its own underlying type): `true`. (Its other cases, `any` and unnamed pointer and array types
and slices of other element types it holds of, have no spec yet.) -/
abbrev reflect.tokIdent.spec : Prop :=
  ∀ (T : go.GoType),
  (go.identByName T = true ∨ ∃ E, T = go.SliceType E ∧ go.identByName E = true) →
    {{ isPkgInit (PROP := IProp GF) pkg_id.reflect }}
      (App (Val (@! tokIdent)) (Val #(go.tok T)))
    {{ RET #true; True }}

end spec

end Perennial
