/-
`reflect.Value.Addr`'s spec.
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

/-- `v.Addr()` of an addressable `Value` (`v.flag & flagAddr ≠ 0`) of type `T`: the direct pointer
`Value` of type `*T` holding `v.ptr`, preserving `v.flag & flagRO` (96). -/
abbrev reflect.Value.Addr.spec : Prop :=
  ∀ {T : go.GoType} (v : Value),
  v.typ_' = go.tok T → v.flag' &&& W64 256 ≠ W64 0 →
    {{ isPkgInit (PROP := IProp GF) pkg_id.reflect }}
      (App (Val (v @!! Value.ty @!! go!"Addr")) (Val #()))
    {{ RET #(Value.mk (go.tok (go.PointerType T)) v.ptr' ((v.flag' &&& W64 96) ||| W64 22)); True }}

end spec

end Perennial
