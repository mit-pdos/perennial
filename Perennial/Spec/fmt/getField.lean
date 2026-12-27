/-
`fmt.getField`'s spec.
-/
module

public import Perennial.Proof.fmt.PrintDefs

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : fmt.Assumptions]

/-- `getField(v, i)` of a `Value` holding a struct of type `S` in the variable `q`, for the field
`fd` at the index `i` (`reflect.Value.Field.spec` says more on the conditions), which holds the
printable value `t` (`HoldsTree`): a `Value` that holds a printable value `t'` with the same text:
the field itself, or, if it is an interface that is not nil, what that holds. The tree `t'` is not
larger than `t`. Everything lent comes back from what the result holds. -/
abbrev fmt.getField.spec : Prop :=
  ∀ {S : go.GoType} {fs : List go.field_decl} [S ↓u go.StructType fs] [go.NotLayoutModelled S]
    {V : Type} [ZeroVal V] [TypeRepr (go.StructType fs) V] (fd : go.field_decl) (ex : Bool)
    (v : reflect.Value) (q : Loc) (i : w64) (X : GoVal (GF := GF) (go.fieldDeclType fd)) (t : Tree)
    (R : IProp GF) (dq : DFrac),
  v.typ_' = go.tok S → v.ptr' = interface.mkOk (go.PointerType S) #q →
  v.flag' &&& W64 31 = W64 25 → v.flag' &&& W64 128 ≠ W64 0 → q ≠ null →
  fs.length < 2 ^ 63 → 0 ≤ sint.Z i → fs[sint.nat i]? = some fd →
  go.isBlankField (go.fieldDeclName fd) = false →
  go.exportedName (go.fieldDeclName fd) = some ex → go.fieldSeen S fd = true →
  HoldsTree (fieldRo (v.flag' &&& W64 96) fd ex) (go.fieldDeclType fd) X t R →
    {{ isPkgInit (PROP := IProp GF) pkg_id.fmt ∗
        structFieldRef V (go.fieldDeclName fd) q ↦{dq} X.x }}
      (App (App (Val (@! getField)) (Val #v)) (Val #i))
    {{ (w : reflect.Value) (T' : go.GoType) (X' : GoVal (GF := GF) T') (t' : Tree) (dq' : DFrac),
        RET #w;
        ⌜HoldsTree (w.flag' &&& W64 96) T' X' t' R ∧ t'.text = t.text ∧ sizeOf t' ≤ sizeOf t⌝ ∗
        w.holds T' dq' X'.x ∗
        (w.holds T' dq' X'.x -∗ structFieldRef V (go.fieldDeclName fd) q ↦{dq} X.x) }}

end spec

end Perennial
