/-
`time.Time.Sub`'s spec.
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

/-- Spec of `Time.Sub`: when both `t` and `u` carry a monotonic reading (`Time.hasMono`), the
difference of the readings, saturated (`time.subMonoOf`); otherwise the difference of their wall
clocks, saturated (`time.Time.subWallOf`), when both have their nanoseconds below a second (as every
`Time` Go builds has; Go's `Sub` returns the exact difference when `u.Add(d)` is `t`, else
`minDuration` if `t` is before `u` and `maxDuration` if not). The sign of the latter:
`time.Time.subWallOf_pos`, `time.Time.wallDiff_pos_of_secOf`. -/
abbrev time.Time.Sub.spec : Prop :=
  ∀ (t u : time.Time),
    {{ (True : IProp GF) }}
      (App (Val (t @!! time.Time.ty @!! go!"Sub")) (Val #u))
    {{ (d : w64), RET #d;
        ⌜((t.hasMono && u.hasMono) = true → d = time.subMonoOf t.ext' u.ext') ∧
          ((t.hasMono && u.hasMono) = false → sint.Z t.nsecOf < 1000000000 →
            sint.Z u.nsecOf < 1000000000 → d = time.Time.subWallOf t u)⌝ }}

end spec

end Perennial
