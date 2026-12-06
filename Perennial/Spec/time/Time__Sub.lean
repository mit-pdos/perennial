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

/-- Spec of `Time.Sub`: some duration; when both `t` and `u` carry a monotonic reading
(`Time.hasMono`), the difference of the readings, saturated (`time.subMonoOf`). -/
abbrev time.Time.Sub.spec : Prop :=
  ∀ (t u : time.Time),
    {{ (True : IProp GF) }}
      (App (Val (t @!! time.Time.ty @!! go!"Sub")) (Val #u))
    {{ (d : w64), RET #d;
        ⌜(t.hasMono && u.hasMono) = true → d = time.subMonoOf t.ext' u.ext'⌝ }}

end spec

end Perennial
