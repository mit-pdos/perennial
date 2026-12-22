/-
`strings.IndexFunc`'s spec.
-/
module

public import Perennial.Proof.strings.IndexFuncDefs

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

/-- `strings.IndexFunc(s, f)`, for an `f` that computes the pure predicate `p` on every rune, using
the caller's resources `R` and giving them back (`True` for an `f` that needs none): `indexPred p s`,
the byte index of the first rune of `s` satisfying `p` (as a range loop decodes the runes), or `-1`.
The index fits in an `int`, so it is `-1` only if there is none. -/
abbrev strings.IndexFunc.spec : Prop :=
  ∀ (s : GoString) (f : GoFunc) (p : w32 → Bool) (R : IProp GF),
    {{ isPkgInit (PROP := IProp GF) pkg_id.strings ∗
        □ (∀ r : w32, {{ R }} (App (Val #f) (Val #r)) {{ RET #(p r); R }}) ∗ R }}
      (App (App (Val (@! IndexFunc)) (Val #s)) (Val #f))
    {{ RET #(W64 (indexPred p s)); ⌜indexPred p s < 2 ^ 63⌝ ∗ R }}

end spec

end Perennial
