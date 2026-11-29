/-
`min` and `max` unfold at two arguments only (`PredeclaredSemantics.min_unfold`,
`max_unfold`). `min.impl t n` is `LitPoison` for `n ≠ 2`, which is not a closure
(`CoreSemantics.intoVal_unfold_func`), so a rule at another arity would let the semantics
classes prove `False`. The proofs of `False` below (at one and at three arguments) must fail:
`fail_if_success` errors if one of them goes through. At one and three arguments instance
search finds no rule; at two it does.
-/
module

public import Perennial.Golang.Defn

@[expose] public section

-- the tactics after the step that must fail never run
set_option linter.unreachableTactic false
set_option linter.unusedVariables false

namespace Perennial

section
variable [GooseExts] [GoGlobalContext] [GoLocalContext] [GoSemanticsFunctions]

-- `min(x)`
example [go.CoreSemantics] [go.PredeclaredSemantics] : True := by
  fail_if_success
    suffices False from this.elim
    have h := (go.PredeclaredSemantics.min_unfold (n := 1) (t := go.int)).func_unfold
    rw [go.CoreSemantics.intoVal_unfold_func.intoVal_unfold] at h
    simp [min.impl] at h
  trivial

-- `max(x, y, z)`
example [go.CoreSemantics] [go.PredeclaredSemantics] : True := by
  fail_if_success
    suffices False from this.elim
    have h := (go.PredeclaredSemantics.max_unfold (n := 3) (t := go.int)).func_unfold
    rw [go.CoreSemantics.intoVal_unfold_func.intoVal_unfold] at h
    simp [max.impl] at h
  trivial

-- no rule at one or three arguments
example [go.PredeclaredSemantics] (v : val) : True := by
  fail_if_success have : FuncUnfold go.min [go.int] v := inferInstance
  fail_if_success have : FuncUnfold go.max [go.int, go.int, go.int] v := inferInstance
  trivial

-- the rule at two arguments
example [go.PredeclaredSemantics] : FuncUnfold go.min [go.int, go.int] (min.impl go.int 2) :=
  inferInstance
example [go.PredeclaredSemantics] : FuncUnfold go.max [go.int, go.int] (max.impl go.int 2) :=
  inferInstance
end

end Perennial
