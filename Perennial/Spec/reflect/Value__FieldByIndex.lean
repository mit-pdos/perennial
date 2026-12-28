/-
`reflect.Value.FieldByIndex`'s spec.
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

/-- `v.FieldByIndex([]int{i})`: what `v.Field(i)` returns, with its premises (`Value.Field.spec`). The index is
only read. Nothing is said of a longer index, which the model has as Go does. -/
abbrev reflect.Value.FieldByIndex.spec : Prop :=
  ∀ {S : go.GoType} {fs : List go.field_decl} [S ↓u go.StructType fs] [go.NotLayoutModelled S]
    {V : Type} [ZeroVal V] [TypeRepr (go.StructType fs) V] (fd : go.field_decl)
    [go.NotLayoutModelled (go.fieldDeclType fd)] (k : Nat) (ex : Bool) (v : Value) (q : Loc)
    (i : w64) (s : GoSlice) (dq : DFrac),
  v.typ_' = go.tok S → v.ptr' = interface.mkOk (go.PointerType S) #q →
  v.flag' &&& W64 31 = W64 25 → v.flag' &&& W64 128 ≠ W64 0 → q ≠ null →
  fs.length < 2 ^ 63 → 0 ≤ sint.Z i → fs[sint.nat i]? = some fd →
  go.isBlankField (go.fieldDeclName fd) = false →
  go.exportedName (go.fieldDeclName fd) = some ex → go.fieldSeen S fd = true →
  go.kindOf (_root_.Perennial.underlying (go.fieldDeclType fd)) = some k →
    {{ isPkgInit (PROP := IProp GF) pkg_id.reflect ∗ s ↦*{dq} [i] }}
      (App (Val (v @!! Value.ty @!! go!"FieldByIndex")) (Val #s))
    {{ RET #(Value.mk (go.tok (go.fieldDeclType fd))
        (interface.mkOk (go.PointerType (go.fieldDeclType fd))
          #(structFieldRef V (go.fieldDeclName fd) q))
        (reflect.fieldFlag v.flag' fd ex k)); s ↦*{dq} [i] }}

end spec

end Perennial
