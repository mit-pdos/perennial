/-
`reflect.Value.Field`'s spec.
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

/-- `v.Field(i)` of a `Value` holding a struct of type `S` in the variable `q`, addressable or not
(`flagIndir`: a struct whose values an interface stores in its data word may be held directly,
which the model leaves out), and `i` in range: the `Value` of the field `fd`, which holds the
field's address `&q.fd`, with exactly the flag Go gives (`fieldFlag`). No ownership: the struct is
not read. Not for a blank field, nor an unexported one but of a type of
`go.privateFieldsSeen`, nor where `go.exportedName` is none (the model is stuck).

`V` represents `S`; the field's points-to is `V`'s field of that name. -/
abbrev reflect.Value.Field.spec : Prop :=
  ∀ {S : go.GoType} {fs : List go.field_decl} [S ↓u go.StructType fs] [go.NotLayoutModelled S]
    {V : Type} [ZeroVal V] [TypeRepr (go.StructType fs) V] (fd : go.field_decl)
    [go.NotLayoutModelled (go.fieldDeclType fd)] (k : Nat) (ex : Bool) (v : Value) (q : Loc)
    (i : w64),
  v.typ_' = go.tok S → v.ptr' = interface.mkOk (go.PointerType S) #q →
  v.flag' &&& W64 31 = W64 25 → v.flag' &&& W64 128 ≠ W64 0 → q ≠ null →
  fs.length < 2 ^ 63 → 0 ≤ sint.Z i → fs[sint.nat i]? = some fd →
  go.isBlankField (go.fieldDeclName fd) = false →
  go.exportedName (go.fieldDeclName fd) = some ex → go.fieldSeen S fd = true →
  go.kindOf (_root_.Perennial.underlying (go.fieldDeclType fd)) = some k →
    {{ isPkgInit (PROP := IProp GF) pkg_id.reflect }}
      (App (Val (v @!! Value.ty @!! go!"Field")) (Val #i))
    {{ RET #(Value.mk (go.tok (go.fieldDeclType fd))
        (interface.mkOk (go.PointerType (go.fieldDeclType fd))
          #(structFieldRef V (go.fieldDeclName fd) q))
        (reflect.fieldFlag v.flag' fd ex k)); True }}

end spec

end Perennial
