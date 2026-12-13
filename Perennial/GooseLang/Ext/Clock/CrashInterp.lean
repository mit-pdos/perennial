/-
The crash interpretation of the clock extension (`clockExt`, `Impl.lean`), for the closed lists of
extensions that run with crashes: a crash restarts the machine's monotonic clock
(`clock_semantics`, or any semantics of the clock), so the new boot gets a fresh counter
(`clock_interp`, `Specs.lean`), and the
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
clock's state (under any semantics of the clock). -/
instance clock_crash_interp [S : ExtSemantics clockExt] : ExtCrashInterp clockExt where
  crashStart _ _ := iprop(emp)
  local_crash GF hPre _ _ σ' _ := by
    iintro -
    imod clock_local_init hPre σ' with ⟨%hL', Hc, -⟩
    imodintro
    iexists hL'
    iframe Hc

end Perennial
