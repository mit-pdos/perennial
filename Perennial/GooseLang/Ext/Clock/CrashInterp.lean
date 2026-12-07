/-
The crash interpretation of the clock extension (`clockExt`, `Impl.lean`), for the closed lists of
extensions that run with crashes: a crash restarts the machine's monotonic clock
(`clock_semantics`, or any semantics with `ClockSemOk`), so the new boot gets a fresh counter (`clock_interp`, `Specs.lean`), and the
old boot's bounds (`machineClockLb`) say nothing of it (`crashStart` is `emp`). A module of its own,
as the reflection extension's, so that `Specs.lean` need not import `CrashAdequacy`.
-/
module

public import Perennial.GooseLang.CrashAdequacy
public import Perennial.GooseLang.Ext.Clock.Specs

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode

/-- A crash: the new boot's clock gets a fresh counter and list of readings, at the restarted
clock's state (no readings, under any semantics with `ClockSemOk`). -/
instance clock_crash_interp [S : ExtSemantics clockExt] [ClockSemOk] : ExtCrashInterp clockExt where
  crashStart _ _ := iprop(emp)
  local_crash GF hPre _ σ σ' hc := by
    iintro -
    have hs : clockSorted σ'.hist := by
      rw [ClockSemOk.crash_hist σ σ' hc]; exact List.Pairwise.nil
    imod clock_local_init hPre σ' hs with ⟨%hL', Hc, -⟩
    imodintro
    iexists hL'
    iframe Hc

end Perennial
