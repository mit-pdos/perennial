/-
The clock extension (regression test and semantics witness).

`clockExt` (`Perennial/GooseLang/Ext/Clock/Impl.lean`) is the model of the runtime's clock reading
`time.now`. This file checks, on the semantics itself and through the specs:

* the reading never gets stuck (`now_step_exists`), so adding the clock adds no stuck state;
* a reading is at least the previous one of the boot and is appended to the boot's readings in the
  machine's state (`now_step_mono`), and to the log with the machine's number and boot
  (`now_step_log`);
* a reading happens at a real time not before the current one, which it advances, and the step
  relates the reading and its real time to the boot's readings before it in its local states
  (`now_step_real`): what a drift assumption, a condition on each step, reads;
* a crash keeps the machine's number, counts a boot and lets the clock restart anywhere
  (`crash_restarts`): two readings across a crash need not be ordered;
* through the specs (`wp_clockNow`), two readings in a row are ordered (`two_readings`), and a
  reading's real time is a bound of the real time (`reading_realTime`, through `wp_clockNowAU`);
* over a semantics restricted by a condition `R` on the readings (`clockSemStall R`), the specs
  hold and a reading gets `R` (`restricted_reading`);
* a program whose extensions are `[clockExt]` gets the specs, and its adequacy conditions on the
  initial state are the ghost state's (none).
-/
module

public import Perennial.GooseLang.InitAdequacy
public import Perennial.GooseLang.Ext.Clock.CrashInterp
public import Perennial.GooseLang.Ext.Clock.Restrict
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

/-- A reading is always possible (`clock_step_exists`): the wall clock `(0, 0)`, the boot's last
monotonic reading, at the later of the current real time and the boot's last reading's. -/
theorem now_step_exists (h : GMap Loc (NonAtomic val)) (s : ClockLocal) (g : ClockGlobal) :
    ∃ e' h' s' g', ClockStep "now" #() h s g e' h' s' g' :=
  clock_step_exists h s g

/-- A reading `(mono, τ')` is at least the boot's last reading, and is appended to the boot's
readings. -/
theorem now_step_mono {v : val} {h h' : GMap Loc (NonAtomic val)} {s s' : ClockLocal}
    {g g' : ClockGlobal} {e' : Expr} (hs : ClockStep "now" v h s g e' h' s' g') :
    ∃ mono τ', s'.hist = s.hist ++ [(mono, τ')] ∧
      ∀ m τ, s.hist.getLast? = some (m, τ) → sint.Z m ≤ sint.Z mono ∧ τ ≤ τ' := by
  obtain ⟨-, -, _, _, mono, τ', _, _, _, hle, rfl, -, -⟩ := hs
  exact ⟨mono, τ', rfl, hle⟩

/-- A reading at the real time `τ'`: not before the current real time, it becomes the real time and
the real time of the boot's last reading; the boot's readings before it and the new one are in the
step's local states, which is what a drift assumption on the readings of a boot reads. -/
theorem now_step_real {v : val} {h h' : GMap Loc (NonAtomic val)} {s s' : ClockLocal}
    {g g' : ClockGlobal} {e' : Expr} (hs : ClockStep "now" v h s g e' h' s' g') :
    ∃ τ', g.now ≤ τ' ∧ g'.now = τ' ∧ (s'.hist.getLast?.map Prod.snd) = some τ' ∧
      s'.boot = s.boot ∧ (g'.log.getLast?.map ClockReading.real) = some τ' := by
  obtain ⟨-, -, _, _, _, τ', _, _, hg, _, rfl, rfl, -⟩ := hs
  exact ⟨τ', hg, rfl, by simp, rfl, by simp⟩

/-- A reading is appended to the log, with the machine's number, its boot and the reading
returned. -/
theorem now_step_log {v : val} {h h' : GMap Loc (NonAtomic val)} {s s' : ClockLocal}
    {g g' : ClockGlobal} {e' : Expr} (hs : ClockStep "now" v h s g e' h' s' g') :
    ∃ (m : Nat) (sec : w64) (nsec : w32) (mono : w64),
      s'.machine = some m ∧ (∃ real, g'.log = g.log ++ [⟨m, s.boot, sec, nsec, mono, real⟩]) ∧
      e' = Val (PairV (PairV #sec #nsec) #mono) := by
  obtain ⟨-, -, sec, nsec, mono, real, -, -, -, -, rfl, rfl, rfl⟩ := hs
  exact ⟨_, sec, nsec, mono, rfl, by simp, rfl⟩

/-- A crash keeps the machine's number and counts a boot; the restarted clock's first reading may
be any monotonic value, below the readings of the boot before. -/
theorem crash_restarts (s : ClockLocal) (h : GMap Loc (NonAtomic val)) (g : ClockGlobal)
    (mono : w64) :
    ∃ s', clock_semantics.crash s s' ∧ s'.machine = s.machine ∧ s'.boot = s.boot + 1 ∧
      ∃ e' h' s'' g', ClockStep "now" #() h s' g e' h' s'' g' ∧ s''.hist = [(mono, g.now)] := by
  refine ⟨⟨s.machine, s.boot + 1, []⟩, ⟨rfl, rfl, rfl⟩, rfl, rfl, ?_⟩
  have hn : ∀ (m : w64) (τ : Rat), ([] : List (w64 × Rat)).getLast? = some (m, τ) →
      sint.Z m ≤ sint.Z mono ∧ τ ≤ g.now := by
    intro m τ hr; cases hr
  exact ⟨_, h, _, _, ⟨rfl, rfl, W64 0, W32 0, mono, g.now, by decide, by decide, Rat.le_refl, hn,
    rfl, rfl, rfl⟩, rfl⟩

end semantics

/-! ## The specs -/

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [S : ExtSemantics clockExt] [ClockSemOk]
variable [HasExt clockExt]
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

/-- A reading's real time is a bound of the real time, through the logically atomic spec. -/
theorem reading_realTime (r : w64) :
    {{ machineClockLb (L := hG.goose_localGS) r }}
      (ExternalOp clockExtName "now" (Val #()))
    {{ (sec : w64) (nsec : w32) (mono : w64), RET (PairV (PairV #sec #nsec) #mono);
      ∃ τ' : Rat, realTimeLb (G := hG.goose_globalGS) τ' ∗ machineClockLb (L := hG.goose_localGS) mono }} := by
  iintro %Φ #Hlb HΦ
  iapply wp_clockNowAU r Φ $$ Hlb
  inext
  iintro %sec %nsec %mono %τ' %hist - - - - - Hown
  imodintro
  iframe Hown
  iintro #Hlb' #Hrt
  iapply HΦ
  iexists τ'
  iframe Hrt Hlb'

/-- Over a semantics whose readings satisfy `R` (`clockSemStall R`, `clockSemStall_sat`), a reading
gets `R` against the boot's readings before it, which the boot's readings record. -/
theorem restricted_reading (R : List (w64 × Rat) → w64 × Rat → Prop) (hR : ClockStepSat R)
    (r : w64) :
    {{ machineClockLb (L := hG.goose_localGS) r }}
      (ExternalOp clockExtName "now" (Val #()))
    {{ (sec : w64) (nsec : w32) (mono : w64), RET (PairV (PairV #sec #nsec) #mono);
      ∃ (hist : List (w64 × Rat)) (τ' : Rat), ⌜R hist (mono, τ')⌝ ∗
        machineHist (L := hG.goose_localGS) (hist ++ [(mono, τ')]) }} := by
  iintro %Φ #Hlb HΦ
  iapply wp_clockNowAU r Φ $$ Hlb
  inext
  iintro %sec %nsec %mono %τ' %hist - - - %HR #Hh Hown
  imodintro
  iframe Hown
  iintro - -
  iapply HΦ
  iexists hist, τ'
  iframe Hh
  ipureintro
  exact HR R hR

end spec

-- the restricted semantics has `ClockSemOk` and its readings satisfy `R`
example (R : List (w64 × Rat) → w64 × Rat → Prop) : letI := clockSemStall R; ClockSemOk :=
  clockSemStall_ok R
example (R : List (w64 × Rat) → w64 × Rat → Prop) : letI := clockSemStall R; ClockStepSat R :=
  clockSemStall_sat R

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

-- adequacy's conditions on the initial state: the boot's readings sorted (none, initially)
example (g : GlobalState) (σ : state) (h : σ.world.1.hist = []) :
    extsInitgP g.globalWorld ∧ extsInitP σ.world g.globalWorld :=
  ⟨⟨trivial, trivial⟩, ⟨by show clockSorted _; rw [h]; exact List.Pairwise.nil, trivial⟩⟩

-- the ghost state accepts the semantics' initial states (`goose_adequacy_init`)
example : GooseInitCompat := ⟨inferInstance, trivial⟩

-- and survives crashes (`goose_crash_adequacy`)
example : GooseCrashInterp := ⟨(clock_crash_interp, ⟨⟩)⟩

end closed

end ClockTest

end Perennial
