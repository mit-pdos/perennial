/-
`time.Time.addSec`'s spec.
-/
module

public import Perennial.Proof.time.Base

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

/-- `(*Time).addSec(d)`: a new value of `*t`, with `d` seconds added to the wall clock (saturated,
`time.satSec`), the nanoseconds unchanged; it carries a monotonic reading only if `*t` did (the same
one), and keeps it when the wall clock's seconds field does not overflow. -/
abbrev time.Time.addSec.spec : Prop :=
  ∀ (l : Loc) (tv : time.Time) (d : w64),
    {{ (l ↦ tv : IProp GF) }}
      (App (Val (l @!! go.GoType.PointerType time.Time.ty @!! go!"addSec")) (Val #d))
    {{ (tv' : time.Time), RET #(); l ↦ tv' ∗
        ⌜tv'.hasMono = true → tv.hasMono = true ∧ tv'.ext' = tv.ext'⌝ ∗
        ⌜tv.hasMono = true → 0 ≤ uint.Z tv.wallSec + sint.Z d →
          uint.Z tv.wallSec + sint.Z d ≤ 2 ^ 33 - 1 → tv'.hasMono = true⌝ ∗
        ⌜sint.Z tv'.secOf = time.satSec (sint.Z tv.secOf + sint.Z d) ∧ tv'.nsecOf = tv.nsecOf⌝ }}

end spec

end Perennial
