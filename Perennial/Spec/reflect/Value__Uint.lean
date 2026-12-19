/-
`reflect.Value.Uint`'s spec.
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

/-- `v.Uint()` of an indirect `Value` of an unsigned integer kind (`Uint`..`Uintptr`, 7..12) of
type `T`: the value converted to `uint64`, reading and returning the points-to at `q`. -/
abbrev reflect.Value.Uint.spec : Prop :=
  ∀ {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V] {T u : go.GoType} [T ↓u u]
    [IntoValTyped (GF := GF) V T] (v : Value) (q : Loc) (dq : DFrac) (x : V) (y : w64)
    [go.IsGoStepPureDet (Convert T go.uint64) #x (Val #y)],
  go.isInterfaceType u = false → go.isUntypedNil u = false →
  go.convertExposed T = false →
  v.ptr' = interface.mkOk (go.PointerType T) #q →
  v.flag' &&& W64 31 ∈ [W64 7, W64 8, W64 9, W64 10, W64 11, W64 12] →
    {{ isPkgInit (PROP := IProp GF) pkg_id.reflect ∗ q ↦{dq} x }}
      (App (Val (v @!! Value.ty @!! go!"Uint")) (Val #()))
    {{ RET #y; q ↦{dq} x }}

end spec

end Perennial
