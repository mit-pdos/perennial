/-
`internal.reflectcore.FieldRefAt`'s spec.
-/
module

public import Perennial.Proof.internal.reflectcore.Base

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : internal.reflectcore.Assumptions]

/-- `FieldRefAt(p, i)` of `any(p)` for a non-nil `p : *S`, `S` of underlying type `struct{ fs }`,
and the index `i` of a field `fd` that is not blank, and is exported or a
field of a type of `go.privateFieldsSeen` (`go.fieldSeen`): `any(&p.fd)`. The struct is not read. -/
abbrev internal.reflectcore.FieldRefAt.spec : Prop :=
  ∀ {S : go.GoType} {fs : List go.field_decl} [S ↓u go.StructType fs] [go.NotLayoutModelled S]
    {V : Type} [ZeroVal V] [TypeRepr (go.StructType fs) V] (l : Loc) (i : w64)
    (fd : go.field_decl),
  l ≠ null → 0 ≤ sint.Z i → fs[sint.nat i]? = some fd →
  go.isBlankField (go.fieldDeclName fd) = false → go.fieldSeen S fd = true →
    {{ isPkgInit (PROP := IProp GF) pkg_id.internal.reflectcore }}
      (App (App (Val (@! FieldRefAt)) (Val #(interface.mkOk (go.PointerType S) #l))) (Val #i))
    {{ RET #(interface.mkOk (go.PointerType (go.fieldDeclType fd))
        #(structFieldRef V (go.fieldDeclName fd) l)); True }}

end spec

end Perennial
