/-
The clock's semantics restricted by a condition on the readings, with a proof-only stall: the proof
device for an assumption about the clocks (a bound on their drift), as the file extension's
`fsSemStall` in etcd-grove. Untrusted: nothing here is part of a statement, which stays over
`clock_semantics`.

`clockSemStall R` takes the clock's readings `p` that satisfy `R hist p` (`hist` the boot's readings
before `p`), and where no reading does (an assumption may leave a call none: a drift bound, after
another machine moved real time far ahead), the call steps to itself, nothing changing
(`ClockStallStep`). It has `ClockSemOk` (the specs of `Specs.lean` hold over it) and
`ClockStepSat R` (a proof over it gets `R` at every reading, `wp_clockNowAU`).

What a transfer from a proof over it to a statement over the real semantics under the assumption
needs (etcd-grove's `RobustWithAssumption.of_filtered_ex`, `Robustness/Transfer.lean`):
* `clockSemStall_of_real`: a real reading that satisfies `R` is one of its steps, never its stall;
* `clockSemStall_real_ex`: where it has a step, the real semantics has one.
Its crashes and initial states are the real semantics'.
-/
module

public import Perennial.GooseLang.Ext.Clock.Specs

@[expose] public section

noncomputable section

namespace Perennial

section stall
variable [GooseExts] [GoGlobalContext]

/-- **The proof-only stall**: a reading, from a state where no reading of the clock satisfies `R`,
steps to itself, the heap and the states unchanged. -/
def ClockStallStep (R : List (w64 × Rat) → w64 × Rat → Prop) (o : String) (v : val)
    (h : GMap Loc (NonAtomic val)) (s : ClockLocal) (g : ClockGlobal) (e' : Expr)
    (h' : GMap Loc (NonAtomic val)) (s' : ClockLocal) (g' : ClockGlobal) : Prop :=
  o = "now" ∧ v = #() ∧
    (∀ e0 h0 s0 g0, ClockStep o v h s g e0 h0 s0 g0 → ¬ ∀ p, s0.hist = s.hist ++ [p] → R s.hist p) ∧
    e' = ExternalOp clockExtName o (Val v) ∧ h' = h ∧ s' = s ∧ g' = g

end stall

/-- **The clock's semantics restricted by `R`, with the proof-only stall**: the readings `p` with
`R hist p` (`hist` the boot's readings before `p`), and `ClockStallStep R`; the crashes and initial
states of `clock_semantics`. -/
@[instance_reducible] def clockSemStall (R : List (w64 × Rat) → w64 × Rat → Prop) :
    ExtSemantics clockExt where
  step _ o v h s g e' h' s' g' :=
    (ClockStep o v h s g e' h' s' g' ∧ ∀ p, s'.hist = s.hist ++ [p] → R s.hist p) ∨
      ClockStallStep R o v h s g e' h' s' g'
  crash s s' := clock_semantics.crash s s'
  initLocal s g := clock_semantics.initLocal s g
  initGlobal g := clock_semantics.initGlobal g

theorem clockSemStall_ok (R : List (w64 × Rat) → w64 × Rat → Prop) :
    letI := clockSemStall R; ClockSemOk := by
  letI := clockSemStall R
  refine ⟨?_, ?_, fun _ _ hc => hc.2.2, fun _ _ hi => hi.2.2⟩
  · intro _ _ _ _ _ _ _ _ _ _ _ _ hs
    rcases hs with ⟨hs, -⟩ | ⟨-, -, -, he, hh, hs, hg⟩
    · exact .inl hs
    · exact .inr ⟨he, hh, hs, hg⟩
  · intro _ _ _ h s g
    by_cases hr : ∃ e0 h0 s0 g0, ClockStep "now" #() h s g e0 h0 s0 g0 ∧
        ∀ p, s0.hist = s.hist ++ [p] → R s.hist p
    · obtain ⟨e0, h0, s0, g0, hs, hR⟩ := hr
      exact ⟨e0, h0, s0, g0, .inl ⟨hs, hR⟩⟩
    · exact ⟨_, h, s, g, .inr ⟨rfl, rfl, fun e0 h0 s0 g0 hs hR => hr ⟨e0, h0, s0, g0, hs, hR⟩,
        rfl, rfl, rfl, rfl⟩⟩

theorem clockSemStall_sat (R : List (w64 × Rat) → w64 × Rat → Prop) :
    letI := clockSemStall R; ClockStepSat R := by
  letI := clockSemStall R
  intro _ _ _ h s g e' h' s' g' p hs he
  rcases hs with ⟨-, hR⟩ | ⟨-, -, -, -, -, rfl, -⟩
  · exact hR p he
  · have := congrArg List.length he
    simp at this

/-- Where `clockSemStall R` has a step, the clock's semantics has one. -/
theorem clockSemStall_real_ex [GooseExts] [GoGlobalContext] (R : List (w64 × Rat) → w64 × Rat → Prop)
    {tf : GoTypeFns} {o : String} {v : val} {h : GMap Loc (NonAtomic val)} {s : ClockLocal}
    {g : ClockGlobal} {e' : Expr} {h' : GMap Loc (NonAtomic val)} {s' : ClockLocal}
    {g' : ClockGlobal} (hs : (clockSemStall R).step tf o v h s g e' h' s' g') :
    ∃ e'' h'' s'' g'', clock_semantics.step tf o v h s g e'' h'' s'' g'' := by
  rcases hs with ⟨hs, -⟩ | ⟨rfl, rfl, -⟩
  · exact ⟨_, _, _, _, hs⟩
  · exact clock_step_exists h s g

/-- A reading of the clock's semantics that satisfies `R` is one of `clockSemStall R`'s. -/
theorem clockSemStall_of_real [GooseExts] [GoGlobalContext] (R : List (w64 × Rat) → w64 × Rat → Prop)
    {tf : GoTypeFns} {o : String} {v : val} {h : GMap Loc (NonAtomic val)} {s : ClockLocal}
    {g : ClockGlobal} {e' : Expr} {h' : GMap Loc (NonAtomic val)} {s' : ClockLocal}
    {g' : ClockGlobal} (hs : clock_semantics.step tf o v h s g e' h' s' g')
    (hR : ∀ p, s'.hist = s.hist ++ [p] → R s.hist p) :
    (clockSemStall R).step tf o v h s g e' h' s' g' :=
  .inl ⟨hs, hR⟩

end Perennial

end
