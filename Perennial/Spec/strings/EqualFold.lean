/-
`strings.EqualFold`'s spec.
-/
module

public import Perennial.Proof.strings.Base
public import Perennial.Proof.strings.EqualFoldDefs

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : strings.Assumptions]

/-- `EqualFold(s, t)`: whether `s` and `t`, read as UTF-8, are equal under Unicode simple case
folding (`strings.equalFold`: rune by rune, each rune of `s` in the `SimpleFold` orbit of the
rune of `t` at its position). -/
abbrev strings.EqualFold.spec : Prop :=
  ∀ (s t : GoString),
    {{ isPkgInit (PROP := IProp GF) pkg_id.strings }}
      (App (App (Val (@! EqualFold)) (Val #s)) (Val #t))
    {{ (b : Bool), RET #b; ⌜b = true ↔ strings.equalFold s t⌝ }}

end spec

end Perennial
