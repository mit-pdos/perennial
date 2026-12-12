/-
The Lean declarations derived from a package's translation.

`Emit.package p tr` is the list of Lean commands that declare, from the translation `p`
(the value of the Lean constant named `tr`), what the Go translator's generated file
declares for the package: its `pkg_id`, each function's `GoString` name and `.impl`, the
`PkgInfo` instance, `initialize'` and the `Assumptions` class, with the names and the
terms the Go translator writes (so that proofs about them are unaffected). After each,
it states the theorem that ties it to `p`, proved by evaluation (`kernel_rfl`):
* `F_translation : F = goStr (tr.path ++ "." ++ "F")`;
* `F.impl_translation : tr.implOf "F" tys = some (F.impl ...)`;
* `initialize'_translation : initialize' = Out.initPackage pkg_id.<pkg> [<import>.initialize', ...]`,
  for the imports of `tr`, in order;
* `Assumptions.of_translation : tr.FuncsUnfold → <import>.Assumptions → ... → Assumptions`:
  the assumptions the generated code makes about the Go runtime follow from the meaning of
  the translation (and from the imports' assumptions).

So the translation is the source of truth: every derived declaration is a view of it.
`goose_derive` (`Perennial/Goose/Derive.lean`) elaborates these commands.
-/
module

public import Perennial.Goose.Out
public import Perennial.Goose.Print
public import Perennial.Goose.Naming

@[expose] public section

set_option autoImplicit false

namespace Perennial.Goose.Emit

open Out hiding quote
open Naming

/-- Split a function's full name `"<pkg path>.<name>"` into path and name; a predeclared
function's name has no path. -/
def splitName (f : String) : Option String × String :=
  match (f.splitOn ".").reverse with
  | [n] => (none, n)
  | n :: rest => (some (".".intercalate rest.reverse), n)
  | [] => (none, f)

/-- How the package `path`'s code refers to functions and types (`termIdent`, `pkgRef`,
`LeanTypeDesc`). -/
def naming (path : String) : Out.Naming where
  func f := match splitName f with
    | (none, n) => some ("go." ++ n)
    | (some p, n) => some (if p == path then ident n else quote (toIdent (pkgRef p ++ "." ++ n)))
  type t := match splitName t with
    | (some p, n) => some ((if p == path then ident n else quote (toIdent (pkgRef p ++ "." ++ n))) ++ ".ty")
    | (none, _) => none

def params : String := "[GooseExts] [GoGlobalContext]"
def classParams : String := "[GooseExts] [GoGlobalContext] [GoLocalContext] [GoSemanticsFunctions]"

/-- The Lean binders of a function's type parameters, `«T#tp»`. -/
def tpNames (tps : List String) : List String :=
  (List.range tps.length).map fun i => quote (Out.typeParamName (tps.getD i "_") i)

def tpBinders (tps : List String) : String :=
  if tps.isEmpty then "" else " (" ++ " ".intercalate (tpNames tps) ++ " : go.GoType)"

def tpForall (tps : List String) : String :=
  if tps.isEmpty then "" else "∀ (" ++ " ".intercalate (tpNames tps) ++ " : go.GoType), "

def applied (f : String) (tps : List String) : String :=
  if tps.isEmpty then f else "(" ++ " ".intercalate (f :: tpNames tps) ++ ")"

def pkgId (path : String) : String := "pkg_id." ++ namespace_ path

/-- `importAssumptionName`, for imports with distinct package names. -/
def importAssumption (i : Import) : String := "import_" ++ toIdent i.name ++ "_Assumption"

/-- The text of `initialize'` (`Out.initPackage`). -/
def initText (p : Package) : String :=
  let body := p.imports.foldl (fun (e : Option String) (i : Import) =>
    let call := lapp "App" [lapp "Val" [quote (toIdent (pkgRef i.path ++ ".initialize'"))], "(Val #())"]
    let d := lapp "App" ["(Val doExecute)", call]
    some (match e with
      | none => d
      | some k => lapp "App" [lapp "App" ["(Val exceptionSeq)", lapp "Lam" ["BAnon", k]], d])) none
  let body := body.getD "(App (Val doExecute) (Val #()))"
  lapp "LamV" ["BAnon", lapp "App" [lapp "Val" [lapp "package.init" [pkgId p.path]],
    lapp "Lam" ["BAnon", lapp "App" ["(Val exceptionDo)", body]]]]

/-- The commands that declare what the Go translator declares for `p`, and tie each to `p`,
the value of the constant `tr`. -/
def package (p : Package) (tr : String) : List String := Id.run do
  let ns := namespace_ p.path
  let nm := naming p.path
  let mut cs : List String := [
    "namespace pkg_id",
    s!"noncomputable def {ns} : GoString := {goStrLit p.path}",
    "end pkg_id",
    s!"namespace {ns}",
    s!"theorem pkg_id_translation : {pkgId p.path} = _root_.Perennial.Goose.goStr ({tr}).path := by kernel_rfl"]
  for f in p.funcs do
    let fn := ident f.name
    let impl := quote (f.name ++ ".impl")
    cs := cs ++ [
      s!"noncomputable def {fn} {params} : GoString :=\n  {goStrLit (p.path ++ "." ++ f.name)}",
      s!"theorem {quote (f.name ++ "_translation")} {params} : {fn} = _root_.Perennial.Goose.goStr (({tr}).path ++ \".\" ++ {Out.quote f.name}) := by kernel_rfl",
      s!"noncomputable def {impl} {params}{tpBinders f.typeParams} : val :=\n  {f.impl.toLean f.typeParams nm}",
      s!"theorem {quote (f.name ++ ".impl_translation")} {params} : {tpForall f.typeParams}({tr}).implOf {Out.quote f.name} [{", ".intercalate (tpNames f.typeParams)}] = some {applied impl f.typeParams} := by\n  " ++
        (if f.typeParams.isEmpty then "" else "intros; ") ++ "kernel_rfl"]
  let imps := ", ".intercalate (p.imports.map fun (i : Import) => pkgId i.path)
  cs := cs ++ [
    s!"noncomputable instance info' : PkgInfo {pkgId p.path} where\n  pkgImportedPkgs := [{imps}]",
    s!"noncomputable def initialize' {params} : val :=\n  {initText p}",
    s!"theorem initialize'_translation {params} : initialize' = _root_.Perennial.Goose.Out.initPackage {pkgId p.path} [{", ".intercalate (p.imports.map fun i => quote (toIdent (pkgRef i.path ++ ".initialize'")))}] := by kernel_rfl"]
  -- the Assumptions class (`leanPackagePropClass`)
  let funcFields := p.funcs.map fun f =>
    (f.name ++ "_unfold", tpForall f.typeParams ++ s!"FuncUnfold {ident f.name} [{", ".intercalate (tpNames f.typeParams)}] {applied (quote (f.name ++ ".impl")) f.typeParams}")
  let impFields := p.imports.map fun i => (importAssumption i, quote (pkgRef i.path ++ ".Assumptions"))
  let fields := funcFields ++ impFields
  cs := cs ++ [
    s!"class Assumptions {classParams} : Prop where" ++
      String.join (fields.map fun (n, t) => s!"\n  {n} : {t}")]
  if !fields.isEmpty then
    cs := cs ++ ["attribute [instance] " ++ "\n  ".intercalate (fields.map ("Assumptions." ++ ·.1))]
  -- the assumptions follow from the translation's meaning
  let hyps := String.join (p.imports.map fun i => s!"\n    (h_{importAssumption i} : {quote (pkgRef i.path ++ ".Assumptions")})")
  let proofs := (p.funcs.map fun f =>
      let intro := if f.typeParams.isEmpty then "" else "intro " ++ " ".intercalate (tpNames f.typeParams) ++ "; "
      s!"\n  {f.name}_unfold := by\n    {intro}rw [{quote (f.name ++ "_translation")}]; exact h _ _ _ ({quote (f.name ++ ".impl_translation")} {" ".intercalate (tpNames f.typeParams)})") ++
    (p.imports.map fun i => s!"\n  {importAssumption i} := h_{importAssumption i}")
  cs := cs ++ [
    s!"theorem Assumptions.of_translation {classParams}\n    (h : ({tr}).FuncsUnfold){hyps} :\n    Assumptions where" ++ String.join proofs,
    s!"end {ns}"]
  cs

end Perennial.Goose.Emit
