/-
`reflect.Value.UnsafePointer`'s spec.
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

/-- `v.UnsafePointer()` of a `Value` of kind `Pointer` (22) of the type `*E`, held directly (no
`flagIndir`, 128: as `ValueOf` of a pointer holds it, `isDirectIface`), whose data is the pointer
`l`: `l`, as an `unsafe.Pointer` (the shape `(*fmt.pp).fmtPointer` calls it in, for `%p` of a
pointer). -/
abbrev reflect.Value.UnsafePointer.spec : Prop :=
  ∀ {E : go.GoType} [go.NotLayoutModelled E] (v : Value) (l : Loc),
  v.typ_' = go.tok (go.PointerType E) → v.ptr' = interface.mkOk (go.PointerType E) #l →
  v.flag' &&& W64 31 = W64 22 → v.flag' &&& W64 128 = W64 0 →
    {{ isPkgInit (PROP := IProp GF) pkg_id.reflect }}
      (App (Val (v @!! Value.ty @!! go!"UnsafePointer")) (Val #()))
    {{ RET #l; True }}

end spec

end Perennial
