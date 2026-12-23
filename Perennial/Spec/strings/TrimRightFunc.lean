/-
`strings.TrimRightFunc`'s spec.
-/
module

public import Perennial.Proof.strings.TrimDefs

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

/-- `strings.TrimRightFunc(s, f)`, for an `f` that computes the pure predicate `p` on every rune, using the
caller's resources `R` and giving them back (`True` for an `f` that needs none): `s` without its trailing runes satisfying `p`
(the runes as a range loop decodes them), `trimRightPred p s`. -/
abbrev strings.TrimRightFunc.spec : Prop :=
  ∀ (s : GoString) (f : GoFunc) (p : w32 → Bool) (R : IProp GF),
    {{ isPkgInit (PROP := IProp GF) pkg_id.strings ∗
        □ (∀ r : w32, {{ R }} (App (Val #f) (Val #r)) {{ RET #(p r); R }}) ∗ R }}
      (App (App (Val (@! TrimRightFunc)) (Val #s)) (Val #f))
    {{ RET #(strings.trimRightPred p s); R }}

end spec

end Perennial
