/-
`reflect.directlyAssignable`'s spec.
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

/-- `directlyAssignable(T, T)` of the token of a type `T` that `go.identByName` holds of, or
of an unnamed slice type `[]E` of such an `E`: `true` (`T` is identical to itself). (The model's
other cases have no spec yet.) -/
abbrev reflect.directlyAssignable.spec : Prop :=
  ∀ (T : go.GoType),
  (go.identByName T = true ∨ ∃ E, T = go.SliceType E ∧ go.identByName E = true) →
    {{ isPkgInit (PROP := IProp GF) pkg_id.reflect }}
      (App (App (Val (@! directlyAssignable)) (Val #(go.tok T))) (Val #(go.tok T)))
    {{ RET #true; True }}

end spec

end Perennial
