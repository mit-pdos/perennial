/-
`time.runtimeNano`'s spec.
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

/-- `runtimeNano()` (the runtime's monotonic clock; its Go model reads the primitive stub `now`):
a positive `int64` (Go's readings are positive: `when` and the runtime's timers rely on it),
`nanoOf mono` for a reading `mono` of this machine's clock at least the bound `r` held (signed),
with the new bound `mono` (`machineClockLb`). -/
abbrev time.runtimeNano.spec : Prop :=
  ∀ (r : w64),
    {{ machineClockLb (L := hG.goose_localGS) r }}
      (App (Val (@! time.runtimeNano)) (Val #()))
    {{ (x : w64), RET #x; ⌜0 < sint.Z x⌝ ∗
        ∃ mono : w64, machineClockLb (L := hG.goose_localGS) mono ∗
          ⌜sint.Z r ≤ sint.Z mono ∧ x = time.nanoOf mono⌝ }}

end spec

end Perennial
