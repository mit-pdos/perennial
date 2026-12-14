/-
Shared definitions of the proofs of the Go `log` package: its `isPkgInit`, and `ownLogger`,
the ownership of a `Logger` (what `New` returns and `SetOutput`, `SetPrefix`, `SetFlags` keep).
-/
module

public import Perennial.Proof.ProofPrelude
public import Perennial.Proof.sync.Base
public import Perennial.Proof.sync.atomic.Base
public import Perennial.Proof.io.Base
public import Perennial.Code.log
public import Perennial.GeneratedProof.log

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

namespace log

section wps
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : log.Assumptions]

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.log :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst : GetIsPkgInitWf (IProp GF) pkg_id.log :=
  build_get_is_pkg_init_wf

/-- The `Logger` at `l`, owned whole by one thread (as `New` returns it): `outMu` guards `out`
(`SetOutput` and `Writer` take it), and the atomics `prefix`, `flag` and `isDiscard` are owned
outright. What the logger's fields hold is not tracked: no translated code reads them. -/
def ownLogger (l : Loc) : IProp GF :=
  iprop((∃ γm, sync.isMutex (GF := GF) γm (structFieldRef Logger go!"outMu" l)
      (∃ w : GoInterface, typedPointsto (GF := GF) (structFieldRef Logger go!"out" l) w (DFrac.own 1))) ∗
    (∃ p : Loc, sync.atomic.ownPointer (T' := GoString) (structFieldRef Logger go!"prefix" l)
      (DFrac.own 1) p) ∗
    (∃ f : w32, sync.atomic.ownInt32 (structFieldRef Logger go!"flag" l) (DFrac.own 1) f) ∗
    (∃ b : Bool, sync.atomic.ownBool (structFieldRef Logger go!"isDiscard" l) (DFrac.own 1) b))

end wps

end log

end Perennial
