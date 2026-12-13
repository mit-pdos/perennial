/-
The crash interpretation of the reflection extension (`reflectExt`, `Impl.lean`), for the closed
lists of extensions that run with crashes: the extension has no state and no ghost state
(`reflect_interp`, `Specs.lean`), so a crash keeps nothing and gives nothing (`crashStart` is
`emp`). A module of its own, not in `Specs.lean`: `Perennial.GooseLang.CrashAdequacy`'s import closure
contains `Specs.lean`, so `Specs.lean` cannot import it.
-/
module

public import Perennial.GooseLang.CrashAdequacy
public import Perennial.GooseLang.Ext.Reflect.Specs

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode

/-- A crash: the reflection extension's ghost state (none) stays none (`crashStart` is `emp`). -/
instance reflect_crash_interp : ExtCrashInterp reflectExt where
  crashStart _ _ := iprop(emp)
  local_crash _ _ _ _ _ _ := by
    unfold ExtInterp.localCtx reflect_interp
    simp only
    iintro -
    imodintro
    iexists ()
    isplitl [] <;> itrivial

end Perennial
