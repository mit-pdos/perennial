/-
The clock extension (regression test and semantics witness).

`clockExt` (`Perennial/GooseLang/Ext/Clock/Impl.lean`) is the model of the runtime's clock reading
`time.now`. This file checks, on the semantics itself and through the specs:

* the reading never gets stuck (`now_step_exists`), so adding the clock adds no stuck state;
* a reading is at least the previous one of the boot (`now_step_mono`) and is appended to the log
  with the machine's number and boot (`now_step_log`);
* a crash keeps the machine's number, counts a boot and lets the clock restart anywhere
  (`crash_restarts`): two readings across a crash need not be ordered;
* through the specs (`wp_clockNow`), two readings in a row are ordered (`two_readings`);
* a program whose extensions are `[clockExt]` gets the specs, and its adequacy conditions on the
  initial state are the ghost state's (none).
-/
module

public import Perennial.GooseLang.InitAdequacy
public import Perennial.GooseLang.Ext.Clock.CrashInterp
public import Perennial.Golang.Theory

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

namespace ClockTest

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

/-! ## The semantics -/

section semantics
variable [GooseExts] [GoGlobalContext]

/-- A reading is always possible: the wall clock `(0, 0)` and the previous monotonic reading. -/
theorem now_step_exists (h : GMap Loc (NonAtomic val)) (s : ClockLocal) (g : ClockGlobal) :
    ∃ e' h' s' g', ClockStep "now" #() h s g e' h' s' g' :=
  ⟨_, h, _, _, rfl, rfl, W64 0, W32 0, s.last, by decide, by decide, Int.le_refl _, rfl, rfl, rfl⟩

/-- A reading is at least the previous reading of the boot, and becomes the previous one. -/
theorem now_step_mono {v : val} {h h' : GMap Loc (NonAtomic val)} {s s' : ClockLocal}
    {g g' : ClockGlobal} {e' : Expr} (hs : ClockStep "now" v h s g e' h' s' g') :
    sint.Z s.last ≤ sint.Z s'.last := by
  obtain ⟨-, -, _, _, _, _, _, hle, rfl, -, -⟩ := hs
  exact hle

/-- A reading is appended to the log, with the machine's number, its boot and the reading
returned. -/
theorem now_step_log {v : val} {h h' : GMap Loc (NonAtomic val)} {s s' : ClockLocal}
    {g g' : ClockGlobal} {e' : Expr} (hs : ClockStep "now" v h s g e' h' s' g') :
    ∃ (m : Nat) (sec : w64) (nsec : w32) (mono : w64),
      s'.machine = some m ∧ g'.log = g.log ++ [⟨m, s.boot, sec, nsec, mono⟩] ∧
      e' = Val (PairV (PairV #sec #nsec) #mono) := by
  obtain ⟨-, -, sec, nsec, mono, -, -, -, rfl, rfl, rfl⟩ := hs
  exact ⟨_, sec, nsec, mono, rfl, rfl, rfl⟩

/-- A crash keeps the machine's number and counts a boot; the restarted clock's first reading may
be any monotonic value, below the readings of the boot before. -/
theorem crash_restarts (s : ClockLocal) (h : GMap Loc (NonAtomic val)) (g : ClockGlobal)
    (mono : w64) :
    ∃ s', clock_semantics.crash s s' ∧ s'.machine = s.machine ∧ s'.boot = s.boot + 1 ∧
      ∃ e' h' s'' g', ClockStep "now" #() h s' g e' h' s'' g' ∧ s''.last = mono := by
  refine ⟨⟨s.machine, s.boot + 1, clockMinReading⟩, ⟨rfl, rfl, rfl⟩, rfl, rfl, ?_⟩
  refine ⟨_, h, _, _, ⟨rfl, rfl, W64 0, W32 0, mono, by decide, by decide, ?_, rfl, rfl, rfl⟩, rfl⟩
  have := BitVec.le_toInt mono
  simp only [clockMinReading, sint.Z]
  have h63 : (W64 (2 ^ 63) : w64).toInt = -2 ^ 63 := by decide
  omega

end semantics

/-! ## The specs -/

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt clockExt]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]

/-- Two readings in a row: the second monotonic reading is at least the first, which is at least
the bound held. -/
theorem two_readings (r : w64) :
    {{ machineClockLb (L := hG.goose_localGS) r }}
      (let: "a" := ExternalOp clockExtName "now" (Val #()) in
        let: "b" := ExternalOp clockExtName "now" (Val #()) in
        Pair (Snd "a") (Snd "b"))
    {{ (m1 m2 : w64), RET PairV #m1 #m2; ⌜sint.Z r ≤ sint.Z m1 ∧ sint.Z m1 ≤ sint.Z m2⌝ }} := by
  iintro %Φ #Hlb HΦ
  wp_apply (wp_clockNow r) $$ [$Hlb] as %s1 %n1 %m1 ⟨%-, %H1, #Hlb1⟩
  wp_apply (wp_clockNow m1) $$ [$Hlb1] as %s2 %n2 %m2 ⟨%-, %H2, #Hlb2⟩
  iapply HΦ
  ipureintro
  exact ⟨H1, H2⟩

end spec

/-! ## A program with the clock -/

@[reducible] def clockExts : GooseExts := ⟨[clockExt]⟩

attribute [local instance] clockExts

@[reducible] def clockSemantics : GooseSemantics := ⟨(clock_semantics, ⟨⟩)⟩

@[reducible] def clockInterp : GooseInterp := ⟨(clock_interp, ⟨⟩)⟩

attribute [local instance] clockSemantics clockInterp

set_option linter.defProp false in
@[reducible] def clockExts_hasClock : HasExt clockExt where
  registered := rfl
  sem_eq := rfl
  interp_eq := rfl

attribute [local instance] clockExts_hasClock

section closed
variable [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [G : GooseGlobalGS hlc GF] [L : GooseLocalGS GF]
variable {s : Stuckness} {E : CoPset}

-- the clock's spec applies to the program
example (r : w64) :
    {{ machineClockLb (L := L) r }} (ExternalOp clockExtName "now" (Val #())) @ s; E
    {{ (sec : w64) (nsec : w32) (mono : w64), RET (PairV (PairV #sec #nsec) #mono);
      ⌜0 ≤ sint.Z nsec ∧ sint.Z nsec < 1000000000⌝ ∗ ⌜sint.Z r ≤ sint.Z mono⌝ ∗
      machineClockLb mono }} := wp_clockNow r

-- the log of a shared state is its clock component's
example (g : GlobalState) : clockLog g = g.globalWorld.1.log := rfl

-- adequacy's conditions on the initial state: none
example (g : GlobalState) (σ : state) :
    extsInitgP g.globalWorld ∧ extsInitP σ.world g.globalWorld :=
  ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩

-- the ghost state accepts the semantics' initial states (`goose_adequacy_init`)
example : GooseInitCompat := ⟨inferInstance, trivial⟩

-- and survives crashes (`goose_crash_adequacy`)
example : GooseCrashInterp := ⟨(clock_crash_interp, ⟨⟩)⟩

end closed

end ClockTest

end Perennial
