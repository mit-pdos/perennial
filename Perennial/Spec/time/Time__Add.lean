/-
`time.Time.Add`'s spec.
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

/-- Spec of `Time.Add`: some time `t'`. When `t` carries a monotonic reading, so does `t'` if
neither the wall clock's seconds field nor `ext + d` overflows (`Time.addMonoOk`), and when `t'`
carries one it is `t`'s plus `d` (Go strips the reading on an overflow, never saturates it); `t'`
carries one only if `t` does. Its wall clock is `t`'s plus `d`: with `t`'s nanoseconds below a
second (as in every `Time` Go builds), `t'`'s are `(nsec + d) mod 1e9` and its seconds `t`'s plus
`(nsec + d) div 1e9` (rounded down), saturated at `±(2^63 - 1)` when they overflow (`time.satSec`). -/
abbrev time.Time.Add.spec : Prop :=
  ∀ (t : time.Time) (d : time.Duration),
    {{ (True : IProp GF) }}
      (App (Val (t @!! time.Time.ty @!! go!"Add")) (Val #d))
    {{ (t' : time.Time), RET #t';
        ⌜(t.hasMono = true → (t'.hasMono = true → t'.ext' = t.ext' + d) ∧
          (time.Time.addMonoOk t d → t'.hasMono = true)) ∧
          (t'.hasMono = true → t.hasMono = true) ∧
          (sint.Z t.nsecOf < 1000000000 →
            sint.Z t'.secOf =
              time.satSec (sint.Z t.secOf + (sint.Z t.nsecOf + sint.Z d) / 1000000000) ∧
            sint.Z t'.nsecOf = (sint.Z t.nsecOf + sint.Z d) % 1000000000)⌝ }}

end spec

end Perennial
