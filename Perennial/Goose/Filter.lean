/-
How a package's goose config treats each declaration: a port of goose's declaration filter
(`goose/declfilter/declfilter.go`), so that Lean goose, not the exporter, decides what to
translate. The exporter copies the config (`Go.Config`); `util.ExtendFilter`'s additions
(`translate_types`) are still computed in Go and exported as `extraTranslated`.
-/
module

public import Perennial.Goose.GoAst

@[expose] public section

set_option autoImplicit false

namespace Perennial.Goose

/-- `declfilter.Action` -/
inductive Action where
  | translate | axiomatize | trust | skip
deriving DecidableEq, Repr, Inhabited

namespace Filter

/-- `p` is a prefix of `s`. -/
def isPrefix : List Char → List Char → Bool
  | [], _ => true
  | a :: as, b :: bs => a == b && isPrefix as bs
  | _ :: _, [] => false

/-- What follows the first occurrence of `p` in `s`. -/
def after (p : List Char) : List Char → Option (List Char)
  | [] => if p.isEmpty then some [] else none
  | c :: cs => if isPrefix p (c :: cs) then some ((c :: cs).drop p.length) else after p cs

/-- The rest of a glob match: `s` matches `*p₁*p₂*...*pₙ` (the parts after the first `*`). -/
def matchRest : List String → List Char → Bool
  | [], _ => true
  | [last], s =>
    let l := last.toList
    l.length ≤ s.length && isPrefix l (s.drop (s.length - l.length))
  | p :: ps, s => match after p.toList s with
    | some s' => matchRest ps s'
    | none => false

/-- `s` matches the glob `pat`, in which `*` matches any string (`newOp`'s regular expression). -/
def globMatch (pat s : String) : Bool :=
  match pat.splitOn "*" with
  | [] => false
  | [p] => p == s
  | first :: rest =>
    let cs := s.toList
    isPrefix first.toList cs && matchRest rest (cs.drop first.length)

/-- `stringSet.contains`: whether `s` is in the set the patterns describe, built from the
empty set by each pattern in turn (`p` adds what matches `p`, `!p` removes it). -/
def contains (pats : List String) (s : String) : Bool :=
  pats.foldl (fun b p =>
    if p.startsWith "!" then (if globMatch (p.drop 1).toString s then false else b)
    else if globMatch p s then true else b) false

end Filter

namespace Go.Config

/-- `GetAction` (of the filter `util.ExtendFilter` makes): skip > translate > trusted >
axiomatize. -/
def action (c : Config) (name : String) : Action :=
  if c.skip.any (·.1 == name) then .skip
  else if c.extraTranslated.contains name || Filter.contains c.translate name then .translate
  else if Filter.contains c.trusted name then .trust
  else .axiomatize

/-- `ShouldImport` -/
def shouldImport (c : Config) (path : String) : Bool := Filter.contains c.imports path

/-- `HasTrusted` -/
def hasTrusted (c : Config) : Bool := !c.trusted.isEmpty

/-- `SkipReason` -/
def skipReason (c : Config) (name : String) : Option String := (c.skip.find? (·.1 == name)).map (·.2)

end Go.Config

end Perennial.Goose
