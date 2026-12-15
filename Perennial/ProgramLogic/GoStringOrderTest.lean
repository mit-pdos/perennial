/-
Usage of the string order's facts (`Golang/Theory/String.lean`): a point interval
`[key, key ++ "\x00")`, as etcd's watchers and permissions use it, holds exactly `key`, and
Go's `<=` on strings is decided by `<`.
-/
module

public import Perennial.Golang.Theory.String

@[expose] public section

namespace Perennial
namespace GoStringOrderTest

open _root_.Perennial.go

/-- `k` is in `[key, key ++ "\x00")` exactly when it is `key`. -/
theorem mem_point_iff (k key : GoString) :
    (GoStringLe key k ∧ GoStringLt k (key ++ [W8 0])) ↔ k = key := by
  rw [goStringLt_succ_iff]
  constructor
  · rintro ⟨h1, h2⟩; exact goStringLe_antisymm h2 h1
  · rintro rfl; exact ⟨goStringLe_refl _, goStringLe_refl _⟩

/-- A key above `key` is at or above the point interval's end. -/
theorem above_point (k key : GoString) (h : GoStringLt key k) :
    GoStringLe (key ++ [W8 0]) k :=
  (goStringLt_iff_succ_le key k).1 h

example : GoStringLe go!"" go!"a" := goStringLe_nil _
example : GoStringLt go!"ab" (go!"ab" ++ go!"c") := goStringLt_append _ _ (by decide)
example (a b : GoString) : GoStringLe a b ∨ GoStringLe b a := goStringLe_total a b

-- `Classical.choice` since Lean v4.37.0, whose `omega` proofs use it (the order's facts are proved by
-- `omega`); what this checks is that the facts reach no `sorryAx` and no axiom of Perennial.
/-- info: 'Perennial.GoStringOrderTest.mem_point_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mem_point_iff

end GoStringOrderTest
end Perennial
