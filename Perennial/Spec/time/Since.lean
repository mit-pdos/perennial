/-
`time.Since`'s spec.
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

/-- Spec of `time.Since`: from a reading `mono` of this machine's monotonic clock at least the
bound `r` held (signed; the new bound `mono`), some duration; if `t` carries a monotonic reading
(`Time.hasMono`), `t`'s reading subtracted from the current one, `runtimeNano() - startNano`
(`nanoOf mono - s`, for the value `s` of the global `startNano`), saturated (`subMonoOf`), as
`Time.Sub`. It reads `startNano` (`isPkgInit`). -/
abbrev time.Since.spec : Prop :=
  ∀ (r : w64) (t : time.Time),
    {{ isPkgInit (PROP := IProp GF) pkg_id.time ∗ machineClockLb (L := hG.goose_localGS) r }}
      (App (Val (@! time.Since)) (Val #t))
    {{ (d : w64), RET #d;
        ∃ (mono s : w64), machineClockLb (L := hG.goose_localGS) mono ∗
          ⌜sint.Z r ≤ sint.Z mono⌝ ∗ globalAddr time.startNano ↦□ s ∗
          ⌜t.hasMono = true → d = time.subMonoOf (time.nanoOf mono - s) t.ext'⌝ }}

end spec

end Perennial
