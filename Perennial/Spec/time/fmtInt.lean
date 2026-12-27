/-
`time.fmtInt`'s spec.
-/
module

public import Perennial.Proof.time.DurationText

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : time.Assumptions]

/-- `fmtInt(buf, v)` writes the decimal form of `v` at the end of `buf`, which has room for it, and returns the index of its first byte. -/
abbrev time.fmtInt.spec : Prop :=
  ∀ (a : GoSlice) (xs : List w8) (v : w64), (time.natText (uint.nat v)).length ≤ xs.length →
    {{ (a ↦* xs : IProp GF) }}
      (App (App (Val (@! time.fmtInt)) (Val #a)) (Val #v))
    {{ (w : w64) (ys : List w8), RET #w; a ↦* ys ∗
        ⌜ys.length = xs.length ∧ sint.Z w = xs.length - (time.natText (uint.nat v)).length ∧
          ys.drop (sint.nat w) = time.natText (uint.nat v)⌝ }}

end spec

end Perennial
