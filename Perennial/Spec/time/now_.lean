/-
`time.now`'s spec.
-/
module

public import Perennial.Proof.time.Base

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : time.Assumptions]

/-- `now()`, a primitive stub of the model (`TrustedCode/time.lean`; the runtime's `time_now`: the
wall clock and the monotonic clock, the clock extension's reading): some `(sec, nsec, mono)` of its
result types, `nsec` in `[0, 1e9)`, and `mono` at least the bound `r` of this machine's clock in
this boot (signed), with the new bound `mono` (`machineClockLb`). -/
abbrev time.now.spec : Prop :=
  ∀ (r : w64),
    {{ machineClockLb (L := hG.goose_localGS) r }}
      (App (Val (@! time.now)) (Val #()))
    {{ (sec : w64) (nsec : w32) (mono : w64), RET (PairV (PairV #sec #nsec) #mono);
        ⌜0 ≤ sint.Z nsec ∧ sint.Z nsec < 1000000000⌝ ∗ ⌜sint.Z r ≤ sint.Z mono⌝ ∗
        machineClockLb (L := hG.goose_localGS) mono }}

end spec

end Perennial
