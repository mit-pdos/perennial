/-
`time.Duration.Seconds`'s spec.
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

/-- `d.Seconds()` (`float64(d / Second) + float64(d % Second) / 1e9`, over the semantics' IEEE 754
operations): a finite `float64` (of sign `s` and magnitude `m`, value `signed s m`) within one of
the whole seconds `sec = d / Second` (Go's division, truncated toward zero): in `[sec, sec + 1]` if
`d ≥ 0`, in `[sec - 1, sec]` if `d < 0`, and exactly `sec` if `d` is a whole number of seconds;
for `0 ≤ d < 2 ^ 53` that is not a whole number of seconds, strictly above `sec` (so its ceiling
is `⌈d / 1e9⌉`, `float64Trunc_ceil_seconds_exact`). (It is not `d / 1e9` exactly: `nsec / 1e9` and
the sum both round.) -/
abbrev time.Duration.Seconds.spec : Prop :=
  ∀ (d : time.Duration),
    {{ (True : IProp GF) }}
      (App (Val (d @!! time.Duration.ty @!! go!"Seconds")) (Val #()))
    {{ (f : w64), RET #f; ⌜∃ s m, ieee754.binary64.decode f = .finite s m ∧
        (0 ≤ sint.Z d → (((sint.Z d).tdiv 1000000000 : Int) : Rat) ≤ ieee754.signed s m ∧
          ieee754.signed s m ≤ (((sint.Z d).tdiv 1000000000 : Int) : Rat) + 1) ∧
        (sint.Z d < 0 → (((sint.Z d).tdiv 1000000000 : Int) : Rat) - 1 ≤ ieee754.signed s m ∧
          ieee754.signed s m ≤ (((sint.Z d).tdiv 1000000000 : Int) : Rat)) ∧
        ((sint.Z d).tmod 1000000000 = 0 →
          ieee754.signed s m = (((sint.Z d).tdiv 1000000000 : Int) : Rat)) ∧
        (0 ≤ sint.Z d → sint.Z d < 2 ^ 53 → (sint.Z d).tmod 1000000000 ≠ 0 →
          (((sint.Z d).tdiv 1000000000 : Int) : Rat) < ieee754.signed s m)⌝ }}

end spec

end Perennial
