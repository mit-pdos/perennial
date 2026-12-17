/-
`kernel_rfl`: prove `a = b` by `Eq.refl a`, checked by the kernel only.

Lean goose's outputs are computed by structural recursion, which the kernel reduces, but which
the elaborator's `whnf` sometimes does not unfold (a `match` on a list inside a structural
recursion over a nested inductive). As `decide +kernel` does for decidable propositions, this
skips the elaborator's definitional-equality check: the proof is an auxiliary theorem whose
value `Eq.refl a` the kernel checks against `a = b` when it is added.
-/
module

public import Lean

public section

open Lean Elab Tactic Meta

namespace Perennial.Goose

/-- Close `a = b` by `Eq.refl a`, checked by the kernel only. -/
elab "kernel_rfl" : tactic => do
  let goal ← getMainGoal
  goal.withContext do
    let tgt ← instantiateMVars (← goal.getType)
    let some (ty, lhs, _) := tgt.eq? | throwError "kernel_rfl: the goal is not an equality"
    let u ← getLevel ty
    let pf := mkApp2 (mkConst ``Eq.refl [u]) ty lhs
    goal.assign (← mkAuxTheorem tgt pf)
    replaceMainGoal []

end Perennial.Goose
