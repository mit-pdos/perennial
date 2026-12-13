/-
`Panic msg` (`PrimOp0.PanicOp`, a run-time panic of a builtin) has no step: it is stuck, and so
neither unwinds to a `PanicV` nor reaches a `Catch` (`recover`). Only `Raise` (`go.panic`) steps
to `PanicV`. Regression test for the review of mit-pdos/perennial#738, which read
`«unsafe».sliceOf`'s `Panic (fn ++ ": len out of range")` (a slice ending in `(maxAddr, 2^64]`,
which gc returns) as a recoverable panic: it is stuck, so a program that reaches it has no proof,
`recover` or not.

`Panic msg` has no subexpression, so its only decomposition into an evaluation context and a
redex is the empty context, and every step of it would be a head step; there is none.
-/
module

public import Perennial.Golang.Theory

@[expose] public section

namespace Perennial
namespace PanicStuckTest

variable [GooseExts] [GooseSemantics] [GoGlobalContext]

/-- `Panic msg` has no head step: no base step (`BaseStep` has no rule for `PanicOp`), and it
does not unwind (it is not a frame around a `PanicV`). -/
theorem panic_no_head_step (msg : String) (σ : CfgState) (κ : List Observation) (e : Expr)
    (σ' : CfgState) (efs : List Expr) : ¬ HeadStep (Panic msg) σ κ e σ' efs := by
  intro h
  cases h with
  | unwind hu =>
    obtain ⟨Ki, _, hk⟩ := hu
    cases Ki <;> simp [fillItem] at hk
  | base _ hb => cases hb

end PanicStuckTest
end Perennial
