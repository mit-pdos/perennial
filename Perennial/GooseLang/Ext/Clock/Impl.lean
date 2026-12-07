/-
The clock extension of GooseLang [Trusted definitions!].

The runtime's clock reading of Go's `time`: `time.now` (defined by the runtime as `time_now`), whose
model (`Perennial/TrustedCode/time.lean`) is this extension's one operation. It returns the wall
clock (seconds and nanoseconds since the Unix epoch) and the machine's monotonic clock (`nanotime`,
nanoseconds), which `time.Now`, `Since`, `Until`, `Time.Sub` and the runtime's timers read.

* `"now"` of `()` returns `(sec, nsec, mono)`: `sec : int64` any value and `nsec : int32` any
  value in `[0, 1e9)` (the wall clock is arbitrary: it may be set, step back, be anything; only its
  nanoseconds are normalized, as the runtime's are), and `mono : int64` any value at
  least (as a signed integer) the machine's previous monotonic reading **of the same boot**, or any
  value at all for the boot's first reading. Every reading is appended to the global log
  (`ClockGlobal.log`), with the machine and the boot it was taken on, in the order of the
  execution's steps.
* **Real time** (`ClockGlobal.now`, a rational number of model-only state, which no program can
  observe): a reading also chooses the real time `τ'` it happens at, any value at least the current
  `now` (and at least the machine's previous reading's, which `now` already is in every execution
  from an initial state), sets `now := τ'`, and records it with the reading (`ClockReading.real`) and
  in the machine's state. So real time never goes back.
* The machine's state keeps the boot's readings so far, each with its real time (`ClockLocal.hist`,
  model-only: the real clock keeps none of it for the program); a reading is at least each of them
  (its monotonic value and its real time), and is appended to them. So a step relates a machine's
  reading to every earlier reading of the boot, in its local states. (From an initial state the
  readings are sorted, so this is the same as at least the last of them.)
* No bound relates the readings to each other beyond that order, nor to real time: a reading may
  stay put or jump by any amount. A theorem that needs a bound on the clocks' drift states it as an
  assumption about the execution: a condition on each reading step over the machine's local states
  (the boot's readings, `hist`), or over the log (`clockLog`).
* Crashes (`ExtSemantics.crash`): the machine keeps its identity, counts one more boot, and its
  monotonic clock restarts: the next reading may be any value (the new boot has no readings,
  `hist = []`). Real time is global: a crash does not change it.
* The step is never stuck: `nsec = 0`, the largest `int64` and a real time at least `now` and every
  real time of the boot's readings are always possible.
* Initial states (`ExtSemantics.initLocal`/`initGlobal`): no machine has read the clock (no
  identity, boot 0, no reading) and the log is empty; the real time `now` is any value. This is
  state only the model has (the log, the identities and boot counts, the boot's readings, which
  the real clock does not keep for the program, and real time): it constrains the model, not the
  real machines; no real state is assumed.

Why this has every behaviour of Go's runtime on Linux (the target the model claims):
* the monotonic readings of one machine within one boot are non-decreasing: the runtime's
  `nanotime` is `CLOCK_MONOTONIC`, which never goes back. (Inside a `testing/synctest` bubble the
  runtime returns the bubble's fake clock instead; the model has no bubble: its
  `internal/synctest.Run` is a `Panic`, `Perennial/TrustedCode/internal/synctest.lean`.)
* the wall clock's nanoseconds are in `[0, 1e9)`: the runtime's `walltime` is `CLOCK_REALTIME`'s
  `timespec`, whose `tv_nsec` is normalized (POSIX `clock_gettime`). (`time.Now` relies on it: a
  negative `nsec` would set the `hasMonotonic` bit of a `Time` that has no monotonic reading.)
No other reading is excluded: the model's readings are those of the previous model (arbitrary
values of the result types) whose monotonic part does not go back within a boot and whose
nanoseconds are normalized.
-/
module

public import Perennial.GooseLang.Lang

@[expose] public section

namespace Perennial

/-- The name of the clock extension: the path of the Go package whose runtime reading it is. -/
abbrev clockExtName : String := "time"

/-- One reading of a machine's clock, as the log records it: the machine (`machine`, the number
the model gave it at its first reading), its boot (`boot`: the number of crashes it had before
the reading), the wall clock (`sec`, `nsec`) and the monotonic clock (`mono`, nanoseconds). -/
structure ClockReading where
  machine : Nat
  boot : Nat
  sec : w64
  nsec : w32
  mono : w64
  /-- the real time of the reading (model-only) -/
  real : Rat
deriving Inhabited

/-- The monotonic reading of `r`, in nanoseconds, as a signed integer. -/
def ClockReading.value (r : ClockReading) : Int := sint.Z r.mono

/-- A machine's clock state: its number (`machine`, given at its first reading), its boot count
(`boot`) and the boot's readings so far, in order, each a monotonic value with the real time it was
taken at (`hist`; empty before the boot's first reading). -/
structure ClockLocal where
  machine : Option Nat
  boot : Nat
  hist : List (w64 × Rat)

instance : Inhabited ClockLocal := ⟨⟨none, 0, []⟩⟩

/-- The clocks' shared state: every reading so far, in the execution's order (`log`), how many
machines have read their clock (`machines`, the next machine number), and the real time (`now`,
model-only: no program observes it). -/
structure ClockGlobal where
  log : List ClockReading
  machines : Nat
  now : Rat

instance : Inhabited ClockGlobal := ⟨⟨[], 0, 0⟩⟩

/-- The clock extension. It has no values of its own. -/
@[reducible] def clockExt : GooseExt where
  name := clockExtName
  Val := Empty
  LocalState := ClockLocal
  GlobalState := ClockGlobal

section clock
variable [GooseExts] [GoGlobalContext]

/-- The step relation of the clock: `"now"` of `()` returns a wall reading (normalized nanoseconds)
and a monotonic one (signed), at a real time `real` not before the
current one; the reading and its real time are at least each of the boot's readings in the machine's
state, to which it appends them; it advances the real time, and appends the reading to the log,
giving the machine its number at its first reading. The heap does not change. -/
def ClockStep (op : String) (v : val) (h : GMap Loc (NonAtomic val)) (s : ClockLocal)
    (g : ClockGlobal) (e' : Expr) (h' : GMap Loc (NonAtomic val)) (s' : ClockLocal)
    (g' : ClockGlobal) : Prop :=
  h' = h ∧
  match op with
  | "now" => v = #() ∧ ∃ (sec : w64) (nsec : w32) (mono : w64) (real : Rat),
      0 ≤ sint.Z nsec ∧ sint.Z nsec < 1000000000 ∧ g.now ≤ real ∧
      (∀ p ∈ s.hist, sint.Z p.1 ≤ sint.Z mono ∧ p.2 ≤ real) ∧
      s' = { machine := some (s.machine.getD g.machines), boot := s.boot,
             hist := s.hist ++ [(mono, real)] } ∧
      g' = { log := g.log ++ [⟨s.machine.getD g.machines, s.boot, sec, nsec, mono, real⟩],
             machines := if s.machine.isSome then g.machines else g.machines + 1,
             now := real } ∧
      e' = Val (PairV (PairV #sec #nsec) #mono)
  | _ => False

end clock

/-- The semantics of the clock. A crash keeps the machine's number, counts a boot and restarts the
monotonic clock (any next reading: the new boot has no readings). A run starts with no machine
having read its clock and an empty log, at any real time (model-only state: no real state is
assumed). -/
instance clock_semantics : ExtSemantics clockExt where
  step := fun _ => ClockStep
  crash s s' := s'.machine = s.machine ∧ s'.boot = s.boot + 1 ∧ s'.hist = []
  initLocal s _ := s.machine = none ∧ s.boot = 0 ∧ s.hist = []
  initGlobal g := g.log = [] ∧ g.machines = 0

/-- The initial states are satisfiable (`ExtSemantics.initLocal`). -/
example : ∃ g s, clock_semantics.initGlobal g ∧ clock_semantics.initLocal s g :=
  ⟨(default : ClockGlobal), (default : ClockLocal), ⟨rfl, rfl⟩, rfl, rfl, rfl⟩

/-- The log of every clock reading of the execution so far, in its order (the shared state `g` of a
program whose extensions include the clock). -/
def clockLog [GooseExts] [ElemExt clockExt] (g : GlobalState) : List ClockReading :=
  (extGlobal clockExt g.globalWorld : ClockGlobal).log

end Perennial
