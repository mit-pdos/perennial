/-
`time.Until`'s spec.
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

/-- Spec of `time.Until`: from a reading `mono` of this machine's monotonic clock at least the
bound `r` held (signed; the new bound `mono`), some duration; if `t` carries a monotonic reading
(`Time.hasMono`), the current reading, `runtimeNano() - startNano` (`nanoOf mono - s`, for the
value `s` of the global `startNano`), subtracted from `t`'s, saturated (`subMonoOf`), as
`Time.Sub`. It reads `startNano` (`isPkgInit`). -/
abbrev time.Until.spec : Prop :=
  ∀ (r : w64) (t : time.Time),
    {{ isPkgInit (PROP := IProp GF) pkg_id.time ∗ machineClockLb (L := hG.goose_localGS) r }}
      (App (Val (@! time.Until)) (Val #t))
    {{ (d : w64), RET #d;
        ∃ (mono s : w64), machineClockLb (L := hG.goose_localGS) mono ∗
          ⌜sint.Z r ≤ sint.Z mono⌝ ∗ globalAddr time.startNano ↦□ s ∗
          ⌜t.hasMono = true → d = time.subMonoOf t.ext' (time.nanoOf mono - s)⌝ }}

end spec

end Perennial
