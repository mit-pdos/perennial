/-
`time.ParseDuration`'s spec.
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

/-- **`time.ParseDuration(s)`**: what `time.parseDuration` says. The duration `s` denotes and a nil
error; or `0` and a fresh `*parseDurationError` about `s`; or, if a component of `s` has a nonzero
fraction with more digits than its unit has decimal places in nanoseconds (`0.0001us`), some duration
and error. (The bound on `s` is `quote`'s, which writes the message about an unknown unit.) -/
abbrev time.ParseDuration.spec : Prop :=
  ∀ (s : GoString), s.length + 2 < 2 ^ 63 →
    {{ isPkgInit (PROP := IProp GF) pkg_id.time }}
      (App (Val (@! time.ParseDuration)) (Val #s))
    {{ (d : w64) (err : GoInterface), RET (PairV #d #err);
        match time.parseDuration s with
        | .ok n => ⌜d = W64 n ∧ err = interface.nil⌝
        | .err => ⌜d = W64 0⌝ ∗ time.parseErrorOf err s
        | .inexact => True }}

end spec

end Perennial
