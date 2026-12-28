/-
`unicode.ToLower`'s spec.
-/
module

public import Perennial.Proof.unicode.CaseDefs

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

/-- `ToLower(r)`: `r` in lower case, `toLower r`, as Go's table `CaseRanges` gives it. -/
abbrev unicode.ToLower.spec : Prop :=
  ∀ (r : w32),
    {{ isPkgInit (PROP := IProp GF) pkg_id.unicode }}
      (App (Val (@! ToLower)) (Val #r))
    {{ RET #(unicode.toLower r); True }}

end spec

end Perennial
