/-
`reflect.Value.NumField`'s spec.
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

/-- `v.NumField()` of a `Value` of kind `Struct` (25) of a type `S` of underlying type
`struct{ fs }`: the number of fields. -/
abbrev reflect.Value.NumField.spec : Prop :=
  ∀ {S : go.GoType} {fs : List go.field_decl} [S ↓u go.StructType fs] [go.NotLayoutModelled S]
    (v : Value),
  v.typ_' = go.tok S → v.flag' &&& W64 31 = W64 25 →
    {{ isPkgInit (PROP := IProp GF) pkg_id.reflect }}
      (App (Val (v @!! Value.ty @!! go!"NumField")) (Val #()))
    {{ RET #(W64 fs.length); True }}

end spec

end Perennial
