/-
`unicode.IsSpace`'s spec.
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

/-- `IsSpace(r)`: whether `r` has Unicode's White_Space property, `isSpace r`. -/
abbrev unicode.IsSpace.spec : Prop :=
  ∀ (r : w32),
    {{ isPkgInit (PROP := IProp GF) pkg_id.unicode }}
      (App (Val (@! IsSpace)) (Val #r))
    {{ RET #(unicode.isSpace r); True }}

end spec

end Perennial
