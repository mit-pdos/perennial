/-
`reflect.Value.CanInt`'s spec.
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

/-- `v.CanInt()`: whether `v`'s kind is `Int`, `Int8`, `Int16`, `Int32` or `Int64` (2..6). -/
abbrev reflect.Value.CanInt.spec : Prop :=
  ∀ (v : Value),
    {{ isPkgInit (PROP := IProp GF) pkg_id.reflect }}
      (App (Val (v @!! Value.ty @!! go!"CanInt")) (Val #()))
    {{ RET #(decide (v.flag' &&& W64 31 ∈ [W64 2, W64 3, W64 4, W64 5, W64 6])); True }}

end spec

end Perennial
