/-
`reflect.Value.mapData`'s spec (an addition of the model).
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

/-- `v.mapData()` of a `Value` holding a map `m` of type `M`, of underlying type `map[Kt]Vt`: `m`, as
a `map[Kt]Vt` in `any`. -/
abbrev reflect.Value.mapData.spec : Prop :=
  ∀ {M Kt Vt : go.GoType} [M ↓u go.MapType Kt Vt] [go.NotLayoutModelled M] (v : Value) (m : Loc)
    (dq : DFrac),
    {{ isPkgInit (PROP := IProp GF) pkg_id.reflect ∗ v.holds M dq m }}
      (App (Val (v @!! Value.ty @!! go!"mapData")) (Val #()))
    {{ RET #(interface.mkOk (go.MapType Kt Vt) #m); v.holds M dq m }}

end spec

end Perennial
