/-
`strings.lastIndexFunc`'s spec.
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

/-- `lastIndexFunc(s, f, truth)`, for an `f` that computes the pure predicate `p` on every rune, using
the caller's resources `R` and giving them back: the byte index of the last rune of `s` (as a range
loop decodes the runes) on which `p` is `truth`, or `-1`. -/
abbrev strings.lastIndexFunc.spec : Prop :=
  ∀ (s : GoString) (f : GoFunc) (truth : Bool) (p : w32 → Bool) (R : IProp GF),
    {{ isPkgInit (PROP := IProp GF) pkg_id.strings ∗
        □ (∀ r : w32, {{ R }} (App (Val #f) (Val #r)) {{ RET #(p r); R }}) ∗ R }}
      (App (App (App (Val (@! strings.lastIndexFunc)) (Val #s)) (Val #f)) (Val #truth))
    {{ RET #(W64 (strings.lastIndexPred (fun r => p r == truth) s));
        ⌜strings.lastIndexPred (fun r => p r == truth) s < 2 ^ 63⌝ ∗ R }}

end spec

end Perennial
