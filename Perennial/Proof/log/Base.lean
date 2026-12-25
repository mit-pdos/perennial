/-
Shared definitions of the proofs of the Go `log` package: its `isPkgInit`, and `ownLogger`
and `ownLoggerDiscard`, the ownership of a `Logger` (what `New` returns and `SetOutput`,
`SetPrefix`, `SetFlags` keep).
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

/-- The `Logger` at `l`, owned whole by one thread (as `New` returns it), whose field `isDiscard`
holds `d`: whether its output is `io.Discard`, in which case its methods that log return at once,
writing nothing. `outMu` guards `out` (`SetOutput` and `Writer` take it), and the atomics `prefix`,
`flag` and `isDiscard` are owned outright. What `out`, `prefix` and `flag` hold is not tracked: no
translated code reads them. -/
def ownLoggerDiscard (l : Loc) (d : Bool) : IProp GF :=
  iprop((∃ γm, sync.isMutex (GF := GF) γm (structFieldRef Logger go!"outMu" l)
      (∃ w : GoInterface, typedPointsto (GF := GF) (structFieldRef Logger go!"out" l) w (DFrac.own 1))) ∗
    (∃ p : Loc, sync.atomic.ownPointer (T' := GoString) (structFieldRef Logger go!"prefix" l)
      (DFrac.own 1) p) ∗
    (∃ f : w32, sync.atomic.ownInt32 (structFieldRef Logger go!"flag" l) (DFrac.own 1) f) ∗
    sync.atomic.ownBool (structFieldRef Logger go!"isDiscard" l) (DFrac.own 1) d)

/-- The `Logger` at `l`, owned whole by one thread, whatever its output is. -/
def ownLogger (l : Loc) : IProp GF := iprop(∃ d : Bool, ownLoggerDiscard l d)

/-- Whether `Logger.SetOutput(w)` finds that `w` is `io.Discard` (`w == io.Discard`): the dynamic
type of `w` is `io.discard`, `Discard`'s, which has one value. -/
def isDiscardWriter (w : GoInterface) : Bool :=
  match w with
  | interface.ok ii => decide (ii.ty = io.discard.ty)
  | interface.nil => false

/-- `io.Discard`'s value (`io.isInit`) is `io.Discard`. -/
theorem isDiscardWriter_discard :
    isDiscardWriter (interface.mkOk io.discard.ty #io.discard.mk) = true :=
  decide_eq_true rfl

theorem ownLoggerDiscard_ownLogger (l : Loc) (d : Bool) :
    ownLoggerDiscard (GF := GF) l d ⊢ ownLogger l := by
  iintro H
  unfold ownLogger
  iexists d
  iexact H

end wps

end log

end Perennial
