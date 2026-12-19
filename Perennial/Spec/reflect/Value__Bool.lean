/-
`reflect.Value.Bool`'s spec.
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

/-- `v.Bool()` of an indirect `Value` of kind `Bool` (1) of a type `T ↓u go.bool`: `b`, reading
and returning the points-to at `q`. -/
abbrev reflect.Value.Bool.spec : Prop :=
  ∀ {T : go.GoType} [T ↓u go.bool] [go.NotLayoutModelled T]
    (v : Value) (q : Loc) (dq : DFrac) (b : Bool),
  v.ptr' = interface.mkOk (go.PointerType T) #q →
  v.flag' &&& W64 31 = W64 1 →
    {{ isPkgInit (PROP := IProp GF) pkg_id.reflect ∗ q ↦{dq} b }}
      (App (Val (v @!! Value.ty @!! go!"Bool")) (Val #()))
    {{ RET #b; q ↦{dq} b }}

end spec

end Perennial
