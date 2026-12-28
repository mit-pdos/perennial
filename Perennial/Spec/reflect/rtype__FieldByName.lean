/-
`reflect.rtype.FieldByName`'s spec.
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

/-- `t.FieldByName(name)` of the `rtype` of a token of `*S`, for a struct type `S`:
* for the name of a field `fd` of `S` itself, the first of that name (Go's fields have different names,
  but for the blank ones): what `t.Field(i)` returns, and `true`, whether or not an embedded struct has a field of that name;
* for `""`, and for a name no field has if `S` has no embedded field: the zero `StructField` and `false`.

Not for another name if `S` has an embedded field: the model does not search the embedded structs. -/
abbrev reflect.rtype.FieldByName.spec : Prop :=
  (∀ {S : go.GoType} {fs : List go.field_decl} [S ↓u go.StructType fs] [go.NotLayoutModelled S]
    (fd : go.field_decl) (ex : Bool) (l : Loc) (i : w64),
  fs.length < 2 ^ 63 → 0 ≤ sint.Z i → fs[sint.nat i]? = some fd →
  go.fieldNameOf fd ≠ go!"" → (∀ fd' ∈ fs.take (sint.nat i), go.fieldNameOf fd' ≠ go.fieldNameOf fd) →
  go.exportedName (go.fieldNameOf fd) = some ex →
    {{ isPkgInit (PROP := IProp GF) pkg_id.reflect }}
      (App (Val ((rtype.mk (interface.mkOk (go.PointerType S) #l)) @!! rtype.ty @!! go!"FieldByName"))
        (Val #(go.fieldNameOf fd)))
    {{ (f : StructField), RET (PairV #f #true);
        ⌜f.Name' = go.fieldNameOf fd ∧
          f.Type' = interface.mkOk rtype.ty #(rtype.mk (go.tok (go.fieldDeclType fd))) ∧
          f.Anonymous' = go.isEmbeddedField fd ∧ (ex = true → f.PkgPath' = go!"")⌝ ∗
        if sint.Z i < 256 then f.Index' ↦*□ [i] else f.Index' ↦* [i] }}) ∧
  (∀ {S : go.GoType} {fs : List go.field_decl} [S ↓u go.StructType fs] [go.NotLayoutModelled S]
    (l : Loc) (name : GoString),
  fs.length < 2 ^ 63 →
  name = go!"" ∨ (∀ fd ∈ fs, go.fieldNameOf fd ≠ name ∧ go.isEmbeddedField fd = false) →
    {{ isPkgInit (PROP := IProp GF) pkg_id.reflect }}
      (App (Val ((rtype.mk (interface.mkOk (go.PointerType S) #l)) @!! rtype.ty @!! go!"FieldByName"))
        (Val #name))
    {{ RET (PairV #(_root_.Perennial.zero_val StructField) #false); True }})

end spec

end Perennial
