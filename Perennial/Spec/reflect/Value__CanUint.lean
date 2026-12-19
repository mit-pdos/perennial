/-
`reflect.Value.CanUint`'s spec.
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

/-- `v.CanUint()`: whether `v`'s kind is `Uint`, `Uint8`, `Uint16`, `Uint32`, `Uint64` or `Uintptr`
(7..12). -/
abbrev reflect.Value.CanUint.spec : Prop :=
  ∀ (v : Value),
    {{ isPkgInit (PROP := IProp GF) pkg_id.reflect }}
      (App (Val (v @!! Value.ty @!! go!"CanUint")) (Val #()))
    {{ RET #(decide (v.flag' &&& W64 31 ∈ [W64 7, W64 8, W64 9, W64 10, W64 11, W64 12])); True }}

end spec

end Perennial
