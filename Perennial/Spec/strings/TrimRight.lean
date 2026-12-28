/-
`strings.TrimRight`'s spec.
-/
module

public import Perennial.Proof.strings.TrimCutsetDefs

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

/-- `strings.TrimRight(s, cutset)`, for an ASCII `cutset` (every byte below 128): `trimRight s cutset`. (A
`cutset` with a byte of 128 or more takes the path through `trimRightUnicode`, which has no spec.) -/
abbrev strings.TrimRight.spec : Prop :=
  ∀ (s cutset : GoString),
    {{ (⌜∀ b ∈ cutset, uint.Z b < 128⌝ : IProp GF) }}
      (App (App (Val (@! TrimRight)) (Val #s)) (Val #cutset))
    {{ RET #(strings.trimRight s cutset); True }}

end spec

end Perennial
