/-
`reflect.Value.FieldByName`'s spec.
-/
module

public import Perennial.Proof.reflect.Holds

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

/-- `v.FieldByName(name)` of a `Value` of a struct type `S`:
* for the name of a field `fd` of `S` itself, the first of that name: what `v.Field(i)` returns, with its
  premises (`Value.Field.spec`), whether or not an embedded struct has a field of that name;
* for `""`, and for a name no field has if `S` has no embedded field: the zero `Value`.

Not for another name if `S` has an embedded field: the model does not search the embedded structs. -/
abbrev reflect.Value.FieldByName.spec : Prop :=
  (∀ {S : go.GoType} {fs : List go.field_decl} [S ↓u go.StructType fs] [go.NotLayoutModelled S]
    {V : Type} [ZeroVal V] [TypeRepr (go.StructType fs) V] (fd : go.field_decl)
    [go.NotLayoutModelled (go.fieldDeclType fd)] (k : Nat) (ex : Bool) (v : Value) (q : Loc)
    (i : w64),
  v.typ_' = go.tok S → v.ptr' = interface.mkOk (go.PointerType S) #q →
  v.flag' &&& W64 31 = W64 25 → v.flag' &&& W64 128 ≠ W64 0 → q ≠ null →
  fs.length < 2 ^ 63 → 0 ≤ sint.Z i → fs[sint.nat i]? = some fd →
  go.isBlankField (go.fieldDeclName fd) = false → go.fieldDeclName fd ≠ go!"" →
  (∀ fd' ∈ fs.take (sint.nat i), go.fieldNameOf fd' ≠ go.fieldDeclName fd) →
  go.exportedName (go.fieldDeclName fd) = some ex → go.fieldSeen S fd = true →
  go.kindOf (_root_.Perennial.underlying (go.fieldDeclType fd)) = some k →
    {{ isPkgInit (PROP := IProp GF) pkg_id.reflect }}
      (App (Val (v @!! Value.ty @!! go!"FieldByName")) (Val #(go.fieldDeclName fd)))
    {{ RET #(Value.mk (go.tok (go.fieldDeclType fd))
        (interface.mkOk (go.PointerType (go.fieldDeclType fd))
          #(structFieldRef V (go.fieldDeclName fd) q))
        (reflect.fieldFlag v.flag' fd ex k)); True }}) ∧
  (∀ {S : go.GoType} {fs : List go.field_decl} [S ↓u go.StructType fs] [go.NotLayoutModelled S]
    (v : Value) (name : GoString),
  v.typ_' = go.tok S → v.flag' &&& W64 31 = W64 25 → fs.length < 2 ^ 63 →
  name = go!"" ∨ (∀ fd ∈ fs, go.fieldNameOf fd ≠ name ∧ go.isEmbeddedField fd = false) →
    {{ isPkgInit (PROP := IProp GF) pkg_id.reflect }}
      (App (Val (v @!! Value.ty @!! go!"FieldByName")) (Val #name))
    {{ RET #(_root_.Perennial.zero_val reflect.Value); True }})

end spec

end Perennial
