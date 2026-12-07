/-
The clock's semantics restricted by a condition on the readings, with a proof-only stall: the proof
device for an assumption about the clocks (a bound on their drift), as the file extension's
`fsSemStall` in etcd-grove. Untrusted: nothing here is part of a statement, which stays over
`clock_semantics`.

`clockSemStall R` takes the clock's readings `new = (mono, real)` that satisfy `R prev new` (`prev`
the boot's previous reading), and where no reading does (an assumption may leave a call none: a
drift bound, after another machine moved real time far ahead), the call steps to itself, nothing
changing (`ClockStallStep`). It has `ClockSemOk` (the specs of `Specs.lean` hold over it) and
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

/-- A reading's condition: the boot's previous reading of `s` and the new one, `s'`'s last. -/
def ClockReadingOk (R : Option (w64 × Nat) → w64 × Nat → Prop) (s s' : ClockLocal) : Prop :=
  ∀ p, s'.last = some p → R s.last p

section stall
variable [GooseExts] [GoGlobalContext]

/-- **The proof-only stall**: a reading, from a state where no reading of the clock satisfies `R`,
steps to itself, the heap and the states unchanged. -/
def ClockStallStep (R : Option (w64 × Nat) → w64 × Nat → Prop) (o : String) (v : val)
    (h : GMap Loc (NonAtomic val)) (s : ClockLocal) (g : ClockGlobal) (e' : Expr)
    (h' : GMap Loc (NonAtomic val)) (s' : ClockLocal) (g' : ClockGlobal) : Prop :=
  o = "now" ∧ v = #() ∧
    (∀ e0 h0 s0 g0, ClockStep o v h s g e0 h0 s0 g0 → ¬ ClockReadingOk R s s0) ∧
    e' = ExternalOp clockExtName o (Val v) ∧ h' = h ∧ s' = s ∧ g' = g

end stall

/-- **The clock's semantics restricted by `R`, with the proof-only stall**: the readings with
`R prev new`, and `ClockStallStep R`; the crashes and initial states of `clock_semantics`. -/
@[instance_reducible] def clockSemStall (R : Option (w64 × Nat) → w64 × Nat → Prop) :
    ExtSemantics clockExt where
  step _ o v h s g e' h' s' g' :=
    (ClockStep o v h s g e' h' s' g' ∧ ClockReadingOk R s s') ∨
      ClockStallStep R o v h s g e' h' s' g'
  crash s s' := clock_semantics.crash s s'
  initLocal s g := clock_semantics.initLocal s g
  initGlobal g := clock_semantics.initGlobal g

theorem clockSemStall_ok (R : Option (w64 × Nat) → w64 × Nat → Prop) :
    letI := clockSemStall R; ClockSemOk := by
  letI := clockSemStall R
  refine ⟨?_, ?_⟩
  · intro _ _ _ _ _ _ _ _ _ _ _ _ hs
    rcases hs with ⟨hs, -⟩ | ⟨-, -, -, he, hh, hs, hg⟩
    · exact .inl hs
    · exact .inr ⟨he, hh, hs, hg⟩
  · intro _ _ _ h s g
    by_cases hr : ∃ e0 h0 s0 g0, ClockStep "now" #() h s g e0 h0 s0 g0 ∧ ClockReadingOk R s s0
    · obtain ⟨e0, h0, s0, g0, hs, hR⟩ := hr
      exact ⟨e0, h0, s0, g0, .inl ⟨hs, hR⟩⟩
    · exact ⟨_, h, s, g, .inr ⟨rfl, rfl, fun e0 h0 s0 g0 hs hR => hr ⟨e0, h0, s0, g0, hs, hR⟩,
        rfl, rfl, rfl, rfl⟩⟩

theorem clockSemStall_sat (R : Option (w64 × Nat) → w64 × Nat → Prop) :
    letI := clockSemStall R; ClockStepSat R := by
  letI := clockSemStall R
  intro _ _ _ h s g h' s' g' sec nsec mono real hs he
  rcases hs with ⟨-, hR⟩ | ⟨-, -, -, hv, -⟩
  · exact hR _ he
  · cases hv

/-- Where `clockSemStall R` has a step, the clock's semantics has one. -/
theorem clockSemStall_real_ex [GooseExts] [GoGlobalContext]
    (R : Option (w64 × Nat) → w64 × Nat → Prop)
    {tf : GoTypeFns} {o : String} {v : val} {h : GMap Loc (NonAtomic val)} {s : ClockLocal}
    {g : ClockGlobal} {e' : Expr} {h' : GMap Loc (NonAtomic val)} {s' : ClockLocal}
    {g' : ClockGlobal} (hs : (clockSemStall R).step tf o v h s g e' h' s' g') :
    ∃ e'' h'' s'' g'', clock_semantics.step tf o v h s g e'' h'' s'' g'' := by
  rcases hs with ⟨hs, -⟩ | ⟨rfl, rfl, -⟩
  · exact ⟨_, _, _, _, hs⟩
  · exact clock_step_exists h s g

/-- A reading of the clock's semantics that satisfies `R` is one of `clockSemStall R`'s. -/
theorem clockSemStall_of_real [GooseExts] [GoGlobalContext]
    (R : Option (w64 × Nat) → w64 × Nat → Prop)
    {tf : GoTypeFns} {o : String} {v : val} {h : GMap Loc (NonAtomic val)} {s : ClockLocal}
    {g : ClockGlobal} {e' : Expr} {h' : GMap Loc (NonAtomic val)} {s' : ClockLocal}
    {g' : ClockGlobal} (hs : clock_semantics.step tf o v h s g e' h' s' g')
    (hR : ClockReadingOk R s s') :
    (clockSemStall R).step tf o v h s g e' h' s' g' :=
  .inl ⟨hs, hR⟩

end Perennial

end
