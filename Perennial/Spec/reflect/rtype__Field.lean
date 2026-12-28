/-
`reflect.rtype.Field`'s spec.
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

/-- `t.Field(i)` of the `rtype` of a token of `*S`, for a struct type `S` and `i` in range: the name,
the type and whether it is embedded of the field `fd`, `[]int{i}` as its index (read-only, as Go's),
and an empty package path if the field is exported. Nothing is said of the package path of another
field, the tag and the offset. Not for a name on which `go.exportedName` is none (the model is stuck). -/
abbrev reflect.rtype.Field.spec : Prop :=
  ∀ {S : go.GoType} {fs : List go.field_decl} [S ↓u go.StructType fs] [go.NotLayoutModelled S]
    (fd : go.field_decl) (ex : Bool) (l : Loc) (i : w64),
  fs.length < 2 ^ 63 → 0 ≤ sint.Z i → fs[sint.nat i]? = some fd →
  go.exportedName (go.fieldNameOf fd) = some ex →
    {{ isPkgInit (PROP := IProp GF) pkg_id.reflect }}
      (App (Val ((rtype.mk (interface.mkOk (go.PointerType S) #l)) @!! rtype.ty @!! go!"Field"))
        (Val #i))
    {{ (f : StructField), RET #f;
        ⌜f.Name' = go.fieldNameOf fd ∧
          f.Type' = interface.mkOk rtype.ty #(rtype.mk (go.tok (go.fieldDeclType fd))) ∧
          f.Anonymous' = go.isEmbeddedField fd ∧ (ex = true → f.PkgPath' = go!"")⌝ ∗
        f.Index' ↦*□ [i] }}

end spec

end Perennial
