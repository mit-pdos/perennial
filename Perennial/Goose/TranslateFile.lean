/-
Lean goose's translation of a whole package: the declarations of the generated file, in the
order the Go translator writes them (`goose/interface.go`'s `files`, `goose/goose.go`'s
`outputDecls`), with function bodies translated by `Perennial/Goose/Translate.lean`.

The ports here follow the declaration level of the Go translator: `funcDecl`'s name
declarations, `imports`/`finalizeImports` (the import names of the `Assumptions` class),
`finalExtraDecls` (`initialize'`) and `leanPackagePropClass`/`leanInfoInstance`
(`goose/lean_types.go`). The file is printed by `Perennial/Goose/File.lean`.
-/
module

public import Perennial.Goose.Translate
public import Perennial.Goose.Filter
public import Perennial.Goose.Naming
public import Perennial.Goose.Print
public import Perennial.Goose.Sha256

@[expose] public section

set_option autoImplicit false

namespace Perennial.Goose

open Out (Decl exnSeq seqE doE doSeq vLam lam call funcResolve store let1 letE)
open Naming

namespace File

/-! ## Imports (`imports`, `finalizeImports`) -/

/-- `importSuffixAlias` -/
def importSuffixAlias (path : String) (k : Nat) : String :=
  let parts := (goPathToIdentPath path).splitOn "/"
  toIdent ("_".intercalate (parts.drop (parts.length - k)))

/-- `uniqueImportAliases`: aliases for the imports `paths` whose package names collide, the
shortest common suffix length that makes them distinct and unused. -/
def uniqueImportAliases (paths : List String) (used : List String) : List (String × String) × List String :=
  let maxParts := paths.foldl (fun m p => max m ((goPathToIdentPath p).splitOn "/").length) 0
  let found := (List.range maxParts).findSome? fun k =>
    let cands := paths.map fun p => (p, importSuffixAlias p (k + 1))
    if cands.all (fun (_, a) => (cands.filter (·.2 == a)).length == 1 && !used.contains a)
    then some cands else none
  match found with
  | some cands => (cands, used ++ cands.map (·.2))
  | none => paths.foldl (fun (acc : List (String × String) × List String) p =>
      -- `base`, else the first of `base_0`, `base_1`, ... not used
      let base := importSuffixAlias p maxParts
      let cands := base :: (List.range (acc.2.length + 1)).map (fun n => base ++ "_" ++ natStr n)
      let alias := (cands.find? (!acc.2.contains ·)).getD base
      (acc.1 ++ [(p, alias)], acc.2 ++ [alias])) ([], used)

/-- `finalizeImports`: the name of each import's field of the `Assumptions` class, by path. -/
def importAssumptions (imps : List Go.Import) : List (String × String) := Id.run do
  let byName (n : String) := imps.filter (·.name == n)
  let mut out : List (String × String) := []
  let mut used : List String := []
  for i in imps do
    if (byName i.name).length == 1 then
      out := out ++ [(i.path, "import_" ++ toIdent i.name ++ "_Assumption")]
      used := used ++ [toIdent i.name]
  let mut seen : List String := []
  for i in imps do
    let group := byName i.name
    if group.length == 1 || seen.contains i.name then continue
    seen := seen ++ [i.name]
    let (aliases, used') := uniqueImportAliases (group.map (·.path)) used
    used := used'
    for (p, a) in aliases do
      out := out ++ [(p, "import_" ++ a ++ "_Assumption")]
  out

/-! ## Lean text (`goose/lean_types.go`) -/

/-- `leanClass` -/
def leanClass (name params : String) (fields : List (String × String)) : String :=
  let head := "class " ++ name ++ params ++ " : Prop"
  if fields.isEmpty then head else
    head ++ " where" ++ String.join (fields.map fun (n, t) => "\n  " ++ quoteComponent n ++ " : " ++ t) ++
      "\n\nattribute [instance] " ++ "\n  ".intercalate (fields.map fun (n, _) => name ++ "." ++ quoteComponent n)

def classParams : String := "[GoGlobalContext] [GoLocalContext] [GoSemanticsFunctions]"

/-- `leanTypeParamBinders` -/
def typeParamBinders (ps : List String) (ty : String) : String :=
  if ps.isEmpty then "" else "(" ++ " ".intercalate (ps.map leanIdent) ++ " : " ++ ty ++ ")"

/-- `leanForall` -/
def forall_ (binders body : String) : String := if binders == "" then body else "∀ " ++ binders ++ ", " ++ body

/-- `leanApplied` -/
def applied (f : String) (args : List String) : String :=
  if args.isEmpty then f else "(" ++ f ++ " " ++ " ".intercalate (args.map leanIdent) ++ ")"

/-- The binder names of a declaration's type parameters (`glang.TypeParamName`). -/
def tpNames (tps : List String) : List String :=
  (List.range tps.length).map fun i => Out.typeParamName (tps.getD i "_") i

end File


/-- What the declaration level needs of each function of the package (`ctx.functions`). -/
structure FileFunc where
  /-- `funcDeclName`: its name, `init.<i>` for an `init` function -/
  name : String
  typeParams : List String
  recovering : Bool

/-- `funcDeclName`: the name of a function or method declaration. -/
def Go.FuncDecl.declName (d : Go.FuncDecl) : String := d.goName

/-- `varAction`: a blank variable is skipped by its position, any other by its name. -/
def varAction (cfg : Go.Config) (v : Go.VarName) : Action :=
  if v.name == "_" && (cfg.skipReason v.blankName).isSome then .skip else cfg.action v.name

/-- `initAction`: an initializer is skipped, translated, or (each of its variables trusted or
axiomatized) run as its variables' `X.init`s. -/
def initAction (cfg : Go.Config) (init : Go.Initializer) : Except String Action :=
  let acts := (init.lhs.map fun v => match varAction cfg v with
    | .trust => Action.axiomatize
    | a => a).eraseDups
  match acts with
  | [a] => pure a
  | as => if as.contains .skip then pure .skip else
    throw ("unsupported: the initializer of " ++ ", ".intercalate (init.lhs.map (·.name)) ++
      " is only partly translated: translate all of its variables or none")

/-- The step of `initialize'` that runs a translated initializer, then `k` (`finalExtraDecls`):
evaluate the right-hand side, convert each value, store each into its variable. -/
def initStep (init : Go.Initializer) (k : Option Out.Expr) : M Out.Expr := do
  let n := init.lhs.length
  let mut e := k
  for i in (List.range n).reverse do
    let v := init.lhs.getD i default
    if v.name != "_" then
      e := some (doSeq (store (← glangType v.ty) (Out.instrApp (.globalVarAddr (pkgPath' (← read) ++ "." ++ v.name)) .unit)
        (.var ("$r" ++ natStr i))) e)
  let mut body := e.getD (doE .unit)
  let rhsTys := match init.rhs.ty with
    | .tuple ts => ts
    | t => [t]
  let rhs ← if n == 1 then pure [← tr .val init.rhs]
    else pure ((List.range n).map fun i => Out.Expr.var ("$ret" ++ natStr i))
  for i in (List.range n).reverse do
    let v := init.lhs.getD i default
    body := let1 ("$r" ++ natStr i) (← implicitConversion (rhsTys.getD i default) (some v.ty) (rhs.getD i default)) body
  if n != 1 then
    body ← liftE (letE ((List.range n).map fun i => "$ret" ++ natStr i) (← tr (.special true) init.rhs) (some body))
  pure body
where pkgPath' (c : Ctx) : String := c.pkg.path

/-- `declSource` with `short`: a declaration of more than 120 characters is cut there, and
ends with the first 8 bytes of its hash. -/
def shortSource (src : String) : String :=
  if src.length > 120 then
    String.ofList (src.toList.take 120) ++ " … [sha256:" ++ Sha256.hexPrefix src 8 ++ "]"
  else src

/-- `docEscape` -/
def docEscape (s : String) : String := (s.replace "-/" "- /").replace "/-" "/ -"

/-- `skippedDecls`: the record of the package's skipped variables, `(name, reason, decl)`. -/
def skippedDecl (path : String) (skipped : List (String × String × String)) : List Decl :=
  if skipped.isEmpty then [] else
    let doc := "/-- The package variables goose does not translate (the `skip` entries of the package's\n" ++
      "goose config): no Lean name, allocation or initialization step, so no translated code names\n" ++
      "them. Trusted: not running each one's Go initializer is unobservable (it terminates, cannot\n" ++
      "panic, and has no effect beyond the variable), for the reason given.\n\n" ++
      String.join (skipped.map fun (n, r, d) =>
        "- `" ++ (n.drop (path.length + 1)).toString ++ "` (`" ++ docEscape (d.replace "`" "'") ++ "`): " ++
          docEscape r ++ "\n")
    let entries := (skipped.map fun (n, r, d) =>
      "\n  ⟨" ++ rawString n ++ ", " ++ rawString r ++ ", " ++ rawString d ++ "⟩")
    [.verbatim (doc ++ "-/\nnoncomputable def skipped' : List go.SkippedVar := [" ++ ",".intercalate entries ++ "]")]

/-- The translation of a whole package: its generated file (`Out.Package.decls`), and each
declaration Lean goose could not translate, with why. -/
def translateFile (pkg : Go.Package) : Result := Id.run do
  let ctx : Ctx := { pkg }
  let cfg := pkg.config
  let path := pkg.path
  let imports := pkg.imports.filter (cfg.shouldImport ·.path)
  let mut constDecls : List Decl := []
  let mut varDecls : List Decl := []
  let mut funcDecls : List Decl := []
  let mut implDecls : List Decl := []
  let mut funcs : List Out.Func := []
  let mut functions : List FileFunc := []
  let mut failures : List (String × String) := []
  -- variables: translated (allocated), trusted without an initializer (their `X.init` run),
  -- skipped (name, reason, declaration)
  let mut globalVars : List Go.VarName := []
  let mut trustedNoInit : List String := []
  let mut skipped : List (String × String × String) := []
  for d in pkg.decls do
    match d with
    | .func f =>
      let name := f.declName
      let rec_ := recovering pkg name
      if f.recv.isNone then
        funcDecls := funcDecls ++ [.goString "" name (path ++ "." ++ name)]
        if rec_ then
          funcDecls := funcDecls ++ [.goString "" (name ++ "'deferred") (path ++ "." ++ name ++ "'deferred")]
        functions := functions ++ [{ name, typeParams := f.typeParams.map (·.name), recovering := rec_ }]
      if cfg.action name != .translate then continue
      match (funcDecl f).run ctx with
      | .ok o =>
        funcs := funcs ++ [o]
        let doc := if f.doc == "" then "" else f.doc ++ "\n\n"
        implDecls := implDecls ++ [.func (doc ++ "go: " ++ f.pos) (o.name ++ ".impl") o.typeParams o.impl]
      | .error e => failures := failures ++ [(name, e)]
    | .consts specs =>
      for s in specs do
        let mut first := true
        for c in s.names do
          let isFirst := first
          first := false
          if c.name == "_" then continue
          match cfg.action c.name with
          | .axiomatize => constDecls := constDecls ++ [.axiom_ c.name "val"]
          | .translate =>
            match (constantLiteral c.info.ty (c.info.val.getD (.unsupported "")) c.info.bits).run ctx with
            | .ok (.val v) => constDecls := constDecls ++ [.constVal (if isFirst then s.comment else "") c.name v]
            | .ok _ => failures := failures ++ [(c.name, "goose bug: a constant that is not a value")]
            | .error e => failures := failures ++ [(c.name, e)]
          | _ => pure ()
    | .vars specs =>
      for s in specs do
        if s.declaresTypes && s.names.any (fun v => varAction cfg v == .translate) then
          failures := failures ++ [(s.source, "unsupported: local type in a package-level variable's initializer")]
        for v in s.names do
          if varAction cfg v == .skip then
            let key := if v.name == "_" then v.blankName else v.name
            skipped := skipped ++ [(path ++ "." ++ key, (cfg.skipReason key).getD "", shortSource s.source)]
            continue
          if v.name == "_" then continue
          varDecls := varDecls ++ [.goString "" v.name (path ++ "." ++ v.name)]
          match cfg.action v.name with
          | .translate => globalVars := globalVars ++ [v]
          | .trust => if !s.hasValues then trustedNoInit := trustedNoInit ++ [v.name]
          | .axiomatize => if s.hasValues then varDecls := varDecls ++ [.axiom_ (v.name ++ "'init") "val"]
          | .skip => pure ()
    | .unsupported w _ => failures := failures ++ [("", w)]
    | .types _ => failures := failures ++ [("", "type declaration")]
  -- finalExtraDecls
  let info := "noncomputable instance info' : PkgInfo " ++ pkgId path ++ " where\n  pkgImportedPkgs := [" ++
    ", ".intercalate (imports.map (pkgId ·.path)) ++ "]"
  let inits := functions.filter (·.name.startsWith "init.")
  let mut e : Option Out.Expr := none
  for f in inits.reverse do
    e := some (doSeq (call (funcResolve (path ++ "." ++ f.name) []) []) e)
  -- a package that skips blank variables lists all of them
  let skipsBlank := cfg.skip.any (·.1.startsWith "_@")
  let blankAxiom : List Decl :=
    if cfg.action "_" == .axiomatize && !skipsBlank then [.axiom_ "_'init" "val"] else []
  for init in pkg.initOrder.reverse do
    match initAction cfg init with
    | .error err => failures := failures ++ [(", ".intercalate (init.lhs.map (·.name)), err)]
    | .ok .skip => pure ()
    | .ok .translate =>
      match (initStep init e).run ctx with
      | .ok k => e := some k
      | .error err => failures := failures ++ [("the initializer of " ++ ", ".intercalate (init.lhs.map (·.name)), err)]
    | .ok _ =>
      for v in init.lhs.reverse do
        e := some (doSeq (call (.val (.global (v.name ++ "'init"))) []) e)
  for i in imports do
    e := some (doSeq (call (.val (.global (pkgRef i.path ++ ".initialize'"))) []) e)
  let mut body := e.getD (doE .unit)
  for x in trustedNoInit.reverse do
    body := doSeq (call (.val (.global (x ++ "'init"))) []) (some body)
  for v in globalVars do
    match (glangType v.ty).run ctx with
    | .ok t => body := doSeq (call (.prim (.globalAlloc (path ++ "." ++ v.name) t)) []) (some body)
    | .error err => failures := failures ++ [(v.name, err)]
  let initV := vLam [] (.app (.prim (.packageInit path)) (lam [] (.app (.prim .exceptionDo) body)))
  let initDecl : Decl := .func "" "initialize'" [] initV
  -- leanPackagePropClass
  let impNames := File.importAssumptions imports
  let funcFields := (functions.filter (cfg.action ·.name != .axiomatize)).map fun f =>
    let name := if f.recovering then f.name ++ "'deferred" else f.name
    let ps := File.tpNames f.typeParams
    (name ++ "_unfold", File.forall_ (File.typeParamBinders ps "go.GoType")
      ("FuncUnfold " ++ leanIdent name ++ " [" ++ ", ".intercalate (ps.map leanIdent) ++ "] " ++
        File.applied (leanIdent (name ++ ".impl")) ps))
  let impFields := imports.map fun i =>
    ((impNames.lookup i.path).getD ("import_" ++ toIdent i.name ++ "_Assumption"),
      quote (pkgRef i.path ++ ".Assumptions"))
  let assumptions := File.leanClass "Assumptions" (" [GooseExts] " ++ File.classParams) (funcFields ++ impFields)
  let finalDecls : List Decl := skippedDecl path skipped ++ [.verbatim info] ++ blankAxiom ++
    [initDecl, .verbatim assumptions]
  pure { pkg := { path, name := pkg.name, funcs
                  imports := imports.map fun i => { path := i.path, name := i.name }
                  decls := constDecls ++ varDecls ++ funcDecls ++ implDecls ++ finalDecls
                  bootstrap := cfg.bootstrap, trusted := cfg.hasTrusted
                  leanRoots := pkg.leanRoots }
         failures }

end Perennial.Goose
