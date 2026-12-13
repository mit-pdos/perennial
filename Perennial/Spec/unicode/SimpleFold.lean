/-
`unicode.SimpleFold`'s spec.
-/
module

public import Perennial.Proof.unicode.Base

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : unicode.Assumptions]

/-- `SimpleFold(r)`: the next rune of `r`'s orbit under Unicode simple case folding,
`simpleFoldOf r`. -/
abbrev unicode.SimpleFold.spec : Prop :=
  ∀ (r : w32),
    {{ isPkgInit (PROP := IProp GF) pkg_id.unicode }}
      (App (Val (@! SimpleFold)) (Val #r))
    {{ RET #(unicode.simpleFoldOf r); True }}

end spec

end Perennial
