/-
`strings.indexFunc`'s spec.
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

/-- `indexFunc(s, f, truth)`, for an `f` as in `IndexFunc`'s spec: the byte index of the first rune
of `s` on which `p` is `truth`, or `-1`. -/
abbrev strings.indexFunc.spec : Prop :=
  ∀ (s : GoString) (f : GoFunc) (truth : Bool) (p : w32 → Bool) (R : IProp GF),
    {{ isPkgInit (PROP := IProp GF) pkg_id.strings ∗
        □ (∀ r : w32, {{ R }} (App (Val #f) (Val #r)) {{ RET #(p r); R }}) ∗ R }}
      (App (App (App (Val (@! strings.indexFunc)) (Val #s)) (Val #f)) (Val #truth))
    {{ RET #(W64 (strings.indexPred (fun r => p r == truth) s));
        ⌜strings.indexPred (fun r => p r == truth) s < 2 ^ 63⌝ ∗ R }}

end spec

end Perennial
