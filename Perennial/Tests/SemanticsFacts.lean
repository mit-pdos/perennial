/-
The facts a set of semantics classes provides, for regression tests that check what the
semantics does not say, whatever the rule that would say it is called.

`withSemanticsFacts ty k` takes a type `∀ binders, _` (the binders: the classes to read, e.g.
`∀ [GooseExts] [GoLocalContext] [GoGlobalContext] [go.Semantics], True`) and gives `k` every
field of every binder whose type is a structure, and recursively of every field whose type is
one (`go.Semantics` → `core_sem` → `predeclared_sem` → `min_unfold`), each with its type. A
test then instantiates each fact's binders and inspects its conclusion
(`forEachInstance`, `functionsOccurrences`). A field that is a family of structures
(`∀ x, S x`) is read as one fact, its own fields are not.
-/
module

public import Perennial.Golang.Defn
public meta import Lean.Elab.Command

@[expose] public section

namespace Perennial.Tests

open Lean Meta Elab

/-- The fields of `s` (its type a structure), and recursively those of its fields whose type
is a structure, up to `depth` levels. Each fact is `(path, its type)`. -/
meta partial def structFacts (path : String) (s : Lean.Expr) (depth : Nat) :
    MetaM (Array (String × Lean.Expr)) := do
  if depth == 0 then return #[]
  let sty ← whnf (← inferType s)
  let some S := sty.getAppFn.constName? | return #[]
  let env ← getEnv
  unless isStructure env S do return #[]
  let mut out := #[]
  for f in getStructureFieldsFlattened env S (includeSubobjectFields := false) do
    let p ← try mkProjection s f catch _ => continue
    let pty ← inferType p
    let name := s!"{path}.{f}"
    out := out.push (name, pty)
    -- a field that is itself an instance of a structure (not a family of them): its fields too
    let pty' ← whnf pty
    unless pty'.isForall do
      out := out ++ (← structFacts name p (depth - 1))
  return out

/-- Runs `k` on every fact of the binders of `ty` (see the module doc), in the context of
those binders (as local instances). -/
meta def withSemanticsFacts {α : Type} (ty : Lean.Expr)
    (k : Array (String × Lean.Expr) → MetaM α) : MetaM α :=
  forallTelescopeReducing ty fun xs _ => do
    let mut out := #[]
    for x in xs do
      let n := (← x.fvarId!.getDecl).userName.eraseMacroScopes
      out := out ++ (← structFacts n.toString x 8)
    k out

/-- The constant `c` applied to its instance arguments (found by instance search in the current
context: the binders of `withSemanticsFacts`), e.g. a package's named type `sort.IntSlice.ty`. -/
meta def constWithInstances (c : Name) : MetaM Lean.Expr := do
  let mut e := mkConst c ((← getConstInfo c).levelParams.map fun _ => Level.zero)
  let mut ty ← inferType e
  while true do
    let .forallE _ d b bi := (← whnf ty) | break
    unless bi.isInstImplicit do throwError "constWithInstances: {c} has a non-instance argument"
    let i ← synthInstance d
    e := mkApp e i
    ty := b.instantiate1 i
  return e

/-- The elements of `e`, a list after unfolding (`[a, b]`, `List.replicate 2 a`), or `none`
when it is not a list literal (a metavariable, a stuck term). -/
meta partial def listElems? (e : Lean.Expr) (fuel : Nat := 16) :
    MetaM (Option (List Lean.Expr)) := do
  if fuel == 0 then return none
  let e ← whnfD (← instantiateMVars e)
  match_expr e with
  | List.nil _ => return some []
  | List.cons _ a t =>
    match ← listElems? t (fuel - 1) with
    | some l => return some (a :: l)
    | none => return none
  | _ => return none

/-- The number of arguments of the constant `c` (its type's binders). -/
meta def constArity (c : Name) : MetaM Nat := do
  forallTelescope (← getConstInfo c).type fun xs _ => return xs.size

/-- The occurrences `(f, type arguments)` of `functions f L` and of `FuncUnfold f L _` in `e`
(each fully applied). -/
meta def functionsOccurrences (e : Lean.Expr) : MetaM (Array (Lean.Expr × Lean.Expr)) := do
  let nFun ← constArity ``GoSemanticsFunctions.functions
  let nUnf ← constArity ``FuncUnfold
  let mut out := #[]
  for sub in subterms e do
    let args := sub.getAppArgs
    if sub.isAppOfArity ``GoSemanticsFunctions.functions nFun then
      out := out.push (args[nFun - 2]!, args[nFun - 1]!)
    else if sub.isAppOfArity ``FuncUnfold nUnf then
      out := out.push (args[nUnf - 3]!, args[nUnf - 2]!)
  return out
where
  subterms (e : Lean.Expr) : Array Lean.Expr :=
    match e with
    | .app f a => #[e] ++ subterms f ++ subterms a
    | .lam _ t b _ | .forallE _ t b _ => #[e] ++ subterms t ++ subterms b
    | .letE _ t v b _ => #[e] ++ subterms t ++ subterms v ++ subterms b
    | .mdata _ b | .proj _ _ b => #[e] ++ subterms b
    | _ => #[e]

/-- Runs `k` on the conclusion of `fact` with its binders replaced by metavariables, once for
each `n ∈ nats` with every binder of type `Nat` set to `n` (a rule stated at every arity is
then seen at each of these), and collects what `k` returns; the metavariables are undone
after each run. -/
meta def forEachInstance {α : Type} (fact : Lean.Expr) (nats : List Nat)
    (k : Lean.Expr → MetaM (Array α)) : MetaM (Array α) := do
  let mut out := #[]
  for n in nats do
    let s ← saveState
    let (mvs, _, concl) ← forallMetaTelescopeReducing fact
    for mv in mvs do
      if (← whnf (← inferType mv)).isConstOf ``Nat then
        mv.mvarId!.assign (mkNatLit n)
    out := out ++ (← k (← instantiateMVars concl))
    s.restore
  return out

end Perennial.Tests
