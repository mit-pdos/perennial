/-
`strings.ContainsAny`'s spec.
-/
module

public import Perennial.Proof.strings.Base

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

/-- `strings.ContainsAny(s, chars)` (`IndexAny(s, chars) >= 0`): for an ASCII `chars` (every
byte below `0x80`), `true` only if a byte of `chars` occurs in `s`. (The converse holds for an `s`
shorter than `2^63`; it is not stated here.) -/
abbrev strings.ContainsAny.spec : Prop :=
  ∀ (s chars : GoString),
    {{ isPkgInit (PROP := IProp GF) pkg_id.strings }}
      (App (App (Val (@! ContainsAny)) (Val #s)) (Val #chars))
    {{ (b : Bool), RET #b;
        ⌜(∀ c ∈ chars, uint.Z c < 0x80) → b = true → ∃ c ∈ s, c ∈ chars⌝ }}

end spec

end Perennial
