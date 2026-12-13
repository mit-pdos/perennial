/-
The clock extension of GooseLang [Trusted definitions!].

The runtime's clock reading of Go's `time`: `time.now` (defined by the runtime as `time_now`), whose
model (`Perennial/TrustedCode/time.lean`) is this extension's one operation. It returns the wall
clock (seconds and nanoseconds since the Unix epoch) and the machine's monotonic clock (`nanotime`,
nanoseconds), which `time.Now`, `Since`, `Until`, `Time.Sub` and the runtime's timers read.

* `"now"` of `()` returns `(sec, nsec, mono)`: `sec : int64` any value and `nsec : int32` any
  value in `[0, 1e9)` (the wall clock is arbitrary: it may be set, step back, be anything; only its
  nanoseconds are normalized, as the runtime's are), and `mono : int64` any value at least (as a
  signed integer) the machine's previous monotonic reading **of the same boot**, or any value at
  all for the boot's first reading.
* **Real time** (`ClockGlobal.now`, nanoseconds, the granularity of the model; model-only state,
  which no program can observe): a reading also chooses the real time `real` it happens at, any
  value at least the current `now` and the machine's previous reading's (which `now` already is in
  every execution from an initial state), and sets `now := real`. So real time never goes back.
* The machine's state keeps the last reading of the boot with its real time
  (`ClockLocal.last = some (mono, real)`, model-only: the real clock keeps none of it for the
  program; `none` since the boot started). So a step relates a machine's consecutive readings of a
  boot, and their real times, in its local states.
* No bound relates the readings to each other beyond that order, nor to real time: a reading may
  stay put or jump by any amount. A theorem that needs a bound on the clocks' drift states it as an
  assumption about the execution: a condition on each reading step over the machine's local states.
* Crashes (`ExtSemantics.crash`): the machine's monotonic clock restarts: the next reading may be any
  value (the new boot has no reading, `last = none`). Real time is global: a crash does not change
  it.
* The step is never stuck: `nsec = 0`, the previous reading itself (any value for the boot's first)
  and the larger of `now` and the previous reading's real time are always possible.
* Initial states (`ExtSemantics.initLocal`/`initGlobal`): no machine has read the clock
  (`last = none`), at any real time `now`. This is state only the model has: it constrains the
  model, not the real machines; no real state is assumed.

Why this has every behaviour of Go's runtime on Linux (the target the model claims):
* the monotonic readings of one machine within one boot are non-decreasing: the runtime's
  `nanotime` is `CLOCK_MONOTONIC`, which never goes back. (Inside a `testing/synctest` bubble the
  runtime returns the bubble's fake clock instead; the model has no bubble: its
  `internal/synctest.Run` is a `Panic`, `Perennial/TrustedCode/internal/synctest.lean`.)
* a reading is one step, ordered with the machine's memory operations: the vDSO fences the counter
  read after the earlier instructions (`rdtsc_ordered`); a later load overtaking it could only be
  observed across a cache line's transfer between cores, far longer than the read.
* the wall clock's nanoseconds are in `[0, 1e9)`: the runtime's `walltime` is `CLOCK_REALTIME`'s
  `timespec`, whose `tv_nsec` is normalized (POSIX `clock_gettime`). (`time.Now` relies on it: a
  negative `nsec` would set the `hasMonotonic` bit of a `Time` that has no monotonic reading.)
No other reading is excluded: a reading is any value of the result types whose monotonic part does
not go back within a boot and whose nanoseconds are normalized. (The real times are model-only: any
reading happens at some real time not before the previous ones.) Evidence for each decision:
`goose/model/runtime/clock_test.go`.
-/
module

public import Perennial.GooseLang.Lang

@[expose] public section

namespace Perennial

/-- The name of the clock extension: the path of the Go package whose runtime reading it is. -/
abbrev clockExtName : String := "time"

/-- A machine's clock state: the last reading of this boot, its monotonic value with the real time
it was taken at (`none` since the boot started). -/
structure ClockLocal where
  last : Option (w64 × Nat)

instance : Inhabited ClockLocal := ⟨⟨none⟩⟩

/-- The clocks' shared state: the real time (`now`, nanoseconds; model-only: no program observes
it). -/
structure ClockGlobal where
  now : Nat

instance : Inhabited ClockGlobal := ⟨⟨0⟩⟩

/-- The clock extension. It has no values of its own. -/
@[reducible] def clockExt : GooseExt where
  name := clockExtName
  Val := Empty
  LocalState := ClockLocal
  GlobalState := ClockGlobal

section clock
variable [GooseExts] [GoGlobalContext]

/-- The step relation of the clock: `"now"` of `()` returns a wall reading (normalized nanoseconds)
and a monotonic one at least the boot's previous one (signed), at a real time `real` not before the
current one nor the previous reading's; the reading becomes the boot's last, with its real time, and
the real time advances to `real`. The heap does not change. -/
def ClockStep (op : String) (v : val) (h : GMap Loc (NonAtomic val)) (s : ClockLocal)
    (g : ClockGlobal) (e' : Expr) (h' : GMap Loc (NonAtomic val)) (s' : ClockLocal)
    (g' : ClockGlobal) : Prop :=
  h' = h ∧
  match op with
  | "now" => v = #() ∧ ∃ (sec : w64) (nsec : w32) (mono : w64) (real : Nat),
      0 ≤ sint.Z nsec ∧ sint.Z nsec < 1000000000 ∧ g.now ≤ real ∧
      (∀ m τ, s.last = some (m, τ) → sint.Z m ≤ sint.Z mono ∧ τ ≤ real) ∧
      s' = { last := some (mono, real) } ∧ g' = { now := real } ∧
      e' = Val (PairV (PairV #sec #nsec) #mono)
  | _ => False

end clock

/-- The semantics of the clock. A crash restarts the monotonic clock (the new boot has no reading).
A run starts with no machine having read its clock, at any real time (model-only state: no real
state is assumed). -/
instance clock_semantics : ExtSemantics clockExt where
  step := fun _ => ClockStep
  crash _ s' := s'.last = none
  initLocal s _ := s.last = none
  initGlobal _ := True

/-- The initial states are satisfiable (`ExtSemantics.initLocal`). -/
example : ∃ g s, clock_semantics.initGlobal g ∧ clock_semantics.initLocal s g :=
  ⟨(default : ClockGlobal), (default : ClockLocal), trivial, rfl⟩

end Perennial
