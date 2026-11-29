/-
The builtins on a named slice type `S` (`type S []E`) unfold by the slice rules, which take
every type of underlying type `[]E` and name `S` itself in their closures (`append_slice`:
`Slice S`, `FuncResolve go.len [S]`, ...). An equation `functions append [S] =
functions append [[]E]` would equate two different closures and give `S = []E`, so the
semantics has none (for `append`, `copy`, `clear`, `make1` and `make2`, whose rules apply at any
type of the right underlying type).

The semantic check (`run_elab` below) reads every fact `go.Semantics` and `sort.Assumptions`
provide, whatever its name or signature (`Perennial/Tests/SemanticsFacts.lean`), and fails if
one relates `append`, `copy`, `clear`, `make1` or `make2` at `sort.IntSlice` (`type IntSlice
[]int`) to the same builtin at another type list: it unifies each occurrence of `functions b L`
or `FuncUnfold b L _` in the fact's conclusion with `L = [IntSlice]` and fails if another
occurrence of `b` in it is then at a different `L`. It also fails if it finds no rule for
`append` at `IntSlice` (the enumeration would then be vacuous). The proof of `False` of #719, at
`sort.IntSlice`, is kept verbatim and must fail: `fail_if_success` errors if it goes through.
-/
module

public import Perennial.Code.sort
public import Perennial.Tests.SemanticsFacts
meta import Perennial.Tests.SemanticsFacts
meta import Lean.Elab.Command

@[expose] public section

-- the tactics after the step that must fail never run
set_option linter.unreachableTactic false

namespace Perennial

section
variable [GooseExts] [GoGlobalContext] [GoLocalContext] [GoSemanticsFunctions]

example [go.CoreSemantics] [go.SliceSemantics] [sort.Assumptions] : True := by
  fail_if_success
    suffices False from this.elim
    haveI : go.NotNamed (go.SliceType go.int) := ⟨trivial⟩
    haveI hu : go.SliceType go.int ↓u go.SliceType go.int := go.CoreSemantics.underlying_not_named
    haveI hS : sort.IntSlice.ty ↓u go.SliceType go.int :=
      ⟨sort.IntSlice.TypeAssumptions.underlying.underlying_unfold.trans hu.is_underlying⟩
    have h1 := (go.SliceSemantics.append_slice (st := sort.IntSlice.ty)
      (elem_type := go.int)).func_unfold
    have h2 := (go.SliceSemantics.append_slice (st := go.SliceType go.int)
      (elem_type := go.int)).func_unfold
    rw [go.SliceSemantics.append_underlying, hS.is_underlying, h2] at h1
    simp [sort.IntSlice.ty] at h1
  trivial
end

open Lean Meta Elab Perennial.Tests in
-- the semantic check: no fact relates a builtin at the named slice type to another type
run_elab do
  let ty ← Term.elabType (← `(∀ [GooseExts] [GoLocalContext] [GoGlobalContext]
    [sem : go.Semantics] [sortA : sort.Assumptions], True))
  withSemanticsFacts ty fun facts => do
  let named ← mkListLit (mkConst ``go.GoType) [← constWithInstances ``sort.IntSlice.ty]
  let builtins := [``go.append, ``go.copy, ``go.clear, ``go.make1, ``go.make2]
  let mut atNamed : Nat := 0
  let mut bad : Array MessageData := #[]
  for (name, fact) in facts do
    let found ← forEachInstance fact [0, 1, 2] fun concl => do
      let occs ← functionsOccurrences concl
      let mut r : Array (Bool × MessageData) := #[]
      for i in [0:occs.size] do
        let (f, L) := occs[i]!
        let f ← instantiateMVars f
        unless builtins.any f.isConstOf do continue
        let s ← saveState
        if ← isDefEq L named then
          if f.isConstOf ``go.append then r := r.push (true, m!"")
          for j in [0:occs.size] do
            let (f', L') := occs[j]!
            if j == i || !(← instantiateMVars f').isConstOf f.constName! then continue
            let L' ← instantiateMVars L'
            unless L' == named do
              r := r.push (false,
                m!"{name}: {← ppExpr f} at {← ppExpr named} and at {← ppExpr L'}")
        s.restore
      return r
    for (ok, msg) in found do
      if ok then atNamed := atNamed + 1 else bad := bad.push msg
  unless bad.isEmpty do
    let msgs ← bad.toList.mapM (·.toString)
    throwError m!"a fact relates a builtin at a named slice type to another type:{indentD
      (MessageData.joinSep (msgs.eraseDups.map toMessageData) "\n")}"
  if atNamed == 0 then
    throwError "found no append rule at sort.IntSlice: the enumeration is vacuous"
  logInfo m!"{facts.size} facts, {atNamed} append rule instances at sort.IntSlice, none relating
    it to another type"

end Perennial
