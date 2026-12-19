/-
`reflect.Value.String`'s spec.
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

/-- `v.String()`:
* for an indirect `Value` of kind `String` (24) of a type `T ↓u go.string`: `s`, reading and
  returning the points-to at `q`;
* for an `Invalid` `Value` (kind 0, e.g. the zero `Value`): `"<invalid Value>"`. -/
abbrev reflect.Value.String.spec : Prop :=
  (∀ {T : go.GoType} [T ↓u go.string] [go.NotLayoutModelled T]
    (v : Value) (q : Loc) (dq : DFrac) (s : GoString),
  v.ptr' = interface.mkOk (go.PointerType T) #q →
  v.flag' &&& W64 31 = W64 24 →
    {{ isPkgInit (PROP := IProp GF) pkg_id.reflect ∗ q ↦{dq} s }}
      (App (Val (v @!! Value.ty @!! go!"String")) (Val #()))
    {{ RET #s; q ↦{dq} s }}) ∧
  (∀ (v : Value),
  v.flag' &&& W64 31 = W64 0 →
    {{ isPkgInit (PROP := IProp GF) pkg_id.reflect }}
      (App (Val (v @!! Value.ty @!! go!"String")) (Val #()))
    {{ RET #(go!"<invalid Value>"); True }})

end spec

end Perennial
