/-
`min` and `max` unfold at two arguments only (`PredeclaredSemantics.min_unfold`,
`max_unfold`). `min.impl t n` is `LitPoison` for `n ≠ 2`, which is not a closure
(`CoreSemantics.intoVal_unfold_func`), so a rule at another arity would let the semantics
classes prove `False`.

The semantic check (`run_elab` below) reads every fact `go.Semantics` provides, whatever its
name or signature (`Perennial/Tests/SemanticsFacts.lean`), instantiates its binders (every
`Nat` binder at 0 to 4, so a rule stated at every arity is seen at each), and fails if one
mentions `functions go.min L`/`functions go.max L` or `FuncUnfold go.min L _`/`go.max L _` with
`L` anything but a list of two types; it also fails if it finds no rule at two arguments (the
enumeration would then be vacuous). The proofs of `False` of #718 (at one and at three
arguments) are kept verbatim and must fail: `fail_if_success` errors if one goes through.
-/
module

public import Perennial.Golang.Defn
public import Perennial.Tests.SemanticsFacts
meta import Perennial.Tests.SemanticsFacts
meta import Lean.Elab.Command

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

-- no rule at one or three arguments that instance search finds (`f_impl` is an `outParam`).
-- Weaker than the semantic check below: it sees only rules stated at a literal list (the rules
-- before #718, `FuncUnfold min (List.replicate n t) _`, are found at no arity, two included).
example [go.PredeclaredSemantics] : True := by
  fail_if_success have : ∃ v, FuncUnfold go.min [go.int] v := ⟨_, inferInstance⟩
  fail_if_success have : ∃ v, FuncUnfold go.max [go.int, go.int, go.int] v := ⟨_, inferInstance⟩
  trivial

-- the rule at two arguments
example [go.PredeclaredSemantics] : FuncUnfold go.min [go.int, go.int] (min.impl go.int 2) :=
  inferInstance
example [go.PredeclaredSemantics] : FuncUnfold go.max [go.int, go.int] (max.impl go.int 2) :=
  inferInstance
end

open Lean Meta Elab Perennial.Tests in
-- the semantic check: no fact of `go.Semantics` determines `min`/`max` at other than two
-- arguments
run_elab do
  let ty ← Term.elabType (← `(∀ [GooseExts] [GoLocalContext] [GoGlobalContext]
    [sem : go.Semantics], True))
  withSemanticsFacts ty fun facts => do
  let mut atTwo : Nat := 0
  let mut bad : Array MessageData := #[]
  for (name, fact) in facts do
    let found ← forEachInstance fact [0, 1, 2, 3, 4] fun concl => do
      let mut r : Array (Bool × MessageData) := #[]
      for (f, L) in ← functionsOccurrences concl do
        let f ← instantiateMVars f
        unless f.isConstOf ``go.min || f.isConstOf ``go.max do continue
        match ← listElems? L with
        | some [_, _] => r := r.push (true, m!"")
        | _ => r := r.push (false, m!"{name}: {← ppExpr f} at {← ppExpr (← instantiateMVars L)}")
      return r
    for (ok, msg) in found do
      if ok then atTwo := atTwo + 1 else bad := bad.push msg
  unless bad.isEmpty do
    let msgs ← bad.toList.mapM (·.toString)
    throwError m!"go.Semantics has min/max rules at other than two arguments:{indentD
      (MessageData.joinSep (msgs.eraseDups.map toMessageData) "\n")}"
  if atTwo == 0 then
    throwError "found no min/max rule at two arguments: the enumeration is vacuous"
  logInfo m!"{facts.size} facts, {atTwo} min/max rule instances at two arguments, none at another"

end Perennial
