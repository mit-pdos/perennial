/-
`time.runtimeNow`'s spec.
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

/-- `runtimeNow()` (the runtime's wall and monotonic clocks; its Go model returns `now()`, the
primitive stub): as `now` (`time.now.spec`). -/
abbrev time.runtimeNow.spec : Prop :=
  ∀ (r : w64),
    {{ machineClockLb (L := hG.goose_localGS) r }}
      (App (Val (@! time.runtimeNow)) (Val #()))
    {{ (sec : w64) (nsec : w32) (mono : w64), RET (PairV (PairV #sec #nsec) #mono);
        ⌜0 ≤ sint.Z nsec ∧ sint.Z nsec < 1000000000⌝ ∗ ⌜sint.Z r ≤ sint.Z mono⌝ ∗
        machineClockLb (L := hG.goose_localGS) mono }}

end spec

end Perennial
