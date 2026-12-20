/-
Shared definitions of the proofs of `internal/testlog`: its `isPkgInit` (the flag `panicOnExit0`,
which `os.Exit` reads through `PanicOnExit0`, is false under its mutex; the test logger `logger`,
which `os.Getenv` reads through `Getenv`, is nil).
-/
module

public import Perennial.Proof.sync.Base
public import Perennial.Proof.sync.atomic.Base
public import Perennial.Code.internal.testlog
public import Perennial.GeneratedProof.internal.testlog

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace internal.testlog

section defns
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : internal.testlog.Assumptions]

/-- The package-initialized state: `panicOnExit0.mu` is a mutex whose invariant holds
`panicOnExit0.val ↦ false`, and `logger` is nil for good. Only `SetPanicOnExit0` and `SetLogger`
(not translated: the `testing` package calls them during a test run) set the flag and the logger;
a program verified with this fact never does. A test binary does, so there `os.Exit(0)` panics
(`goose/model/runtime/exit_test.go`) and `os.Getenv` reports its key to the test logger: the fact
is about a program's start, not a test binary's. -/
abbrev isInit : IProp GF :=
  iprop((∃ γm, sync.isMutex γm (structFieldRef «struct#03d5a6ce» go!"mu" (globalAddr panicOnExit0))
      (typedPointsto (structFieldRef «struct#03d5a6ce» go!"val" (globalAddr panicOnExit0)) false
        (DFrac.own 1))) ∗
    sync.atomic.ownPointer (T' := Interface) (globalAddr logger) DFrac.discard null)

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.internal.testlog :=
  define_is_pkg_init isInit
instance get_isPkgInit_wf_inst : GetIsPkgInitWf (IProp GF) pkg_id.internal.testlog :=
  build_get_is_pkg_init_wf

theorem isInit_access :
    isPkgInit (PROP := IProp GF) pkg_id.internal.testlog ⊢ isInit (GF := GF) := by
  with_unfolding_all exact isPkgInit_access (PROP := IProp GF) pkg_id.internal.testlog

end defns

end internal.testlog

end Perennial
