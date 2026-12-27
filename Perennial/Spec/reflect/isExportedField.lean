/-
`reflect.isExportedField`'s spec (an addition of the model).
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

/-- `isExportedField(name)`: `go.exportedName name`, where it is defined. -/
abbrev reflect.isExportedField.spec : Prop :=
  ∀ (name : GoString) (b : Bool),
  go.exportedName name = some b →
    {{ isPkgInit (PROP := IProp GF) pkg_id.reflect }}
      (App (Val (@! isExportedField)) (Val #name))
    {{ RET #b; True }}

end spec

end Perennial
