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
public import Perennial.Goose.File

@[expose] public section

set_option autoImplicit false

namespace Perennial.Goose

open Out (Decl exnSeq seqE doE doSeq vLam lam call funcResolve store let1 letE)
open Naming
open Go (Ty)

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



/-! ## Types (`goose/types.go`, `goose/lean_types.go`, `goose/anon_structs.go`) -/

namespace File

/-- `recordProjection`: the Lean structure's projection of field `i` named `s`. -/
def recordProjection (i : Nat) (s : String) : String := fieldName i s ++ "'"

/-- `glang.TypeParamValue`: the Lean type binder of the type parameter whose `go.GoType` binder is
`p`. -/
def typeParamValue (p : String) : String := toIdent p ++ "'"

/-- `primed` -/
def primed (ps : List String) : List String := ps.map typeParamValue

/-- `glang.LeanUniverseType`: `GoError` for `error`. -/
def universeType (n : String) : String :=
  match n.toList with
  | c :: cs => "Go" ++ String.ofList (c.toUpper :: cs)
  | [] => "Go"

/-- `lparenS` -/
def lparenS (s : String) : String :=
  if s.startsWith "(" || !(s.any fun c => c == ' ' || c == '\n') then s else "(" ++ s ++ ")"

/-- The binders of `leanTypeParamBinders` without their parentheses, in braces. -/
def implicitOf (binders : String) : String := "{" ++ ((binders.drop 1).dropEnd 1).toString ++ "}"

/-- `leanOpaqueTypeDecl` -/
def opaqueTypeDecl (ns : String) (params : List String) : String :=
  let typeBinders := typeParamBinders params "Type"
  let sep := if typeBinders != "" then " " else ""
  let implicitBinders := if typeBinders != "" then implicitOf typeBinders ++ " " else ""
  let tApplied := applied ns params
  let nonemptyApplied := applied (ns ++ ".nonempty_type") params
  let zvBinders := implicitBinders ++ String.join (params.map fun p => "[ZeroVal " ++ leanIdent p ++ "] ")
  "opaque " ++ ns ++ ".nonempty_type" ++ sep ++ typeBinders ++ " : NonemptyType.{0}\n" ++
  "def " ++ ns ++ sep ++ typeBinders ++ " : Type := " ++ nonemptyApplied ++ ".type\n" ++
  "instance " ++ ns ++ ".nonempty " ++ implicitBinders ++ ": Nonempty " ++ tApplied ++ " := " ++ nonemptyApplied ++ ".property\n" ++
  "opaque " ++ ns ++ ".zero_val " ++ zvBinders ++ ": ZeroVal " ++ tApplied ++ " := ⟨Classical.ofNonempty⟩\n" ++
  "attribute [instance] " ++ ns ++ ".zero_val"

/-- `leanFdsDecl`: the field list `X.fieldsUnsealed` of a struct type, and `X.fields`, an
irreducible copy; `fields` printed (`StructType.LeanFields`). -/
def fdsDecl (name : String) (params : List String) (fields : String) : String :=
  let binders := if params.isEmpty then "" else " " ++ typeParamBinders params "go.GoType"
  let fds := encodedName (name ++ "'fds")
  let fdsU := encodedName (name ++ "'fds_unsealed")
  "@[reducible] noncomputable def " ++ fdsU ++ " [GooseExts] [GoGlobalContext]" ++ binders ++
    " : List go.field_decl :=\n  " ++ fields ++ "\n" ++
  "\n@[irreducible] noncomputable def " ++ fds ++ " [GooseExts] [GoGlobalContext]" ++ binders ++
    " : List go.field_decl :=\n  " ++ applied fdsU params ++ "\n" ++
  "\nnoncomputable instance " ++ quoteComponent ("equals_unfold_" ++ name) ++ " [GooseExts] [GoGlobalContext]" ++
    binders ++ " :\n    EqualsUnfold " ++ applied fds params ++ " " ++ applied fdsU params ++
    " :=\n  ⟨by unfold " ++ fds ++ "; rfl⟩"

/-- The underlying type of a struct type, `go.StructType X.fields` (`leanStructImplBody`), as a
`TypeDecl` of `X.underlying`. -/
def structImplDecl (declName fdsName : String) (params : List String) : String :=
  let fdsArg := if params.isEmpty then leanIdent (fdsName ++ "'fds")
    else Out.lapp (leanIdent (fdsName ++ "'fds")) (params.map leanIdent)
  "@[reducible] noncomputable def " ++ leanIdent (declName ++ "'underlying") ++ " [GooseExts] [GoGlobalContext]" ++
    String.join (params.map fun p => " (" ++ leanIdent p ++ " : go.GoType)") ++ " : go.GoType :=\n  " ++
    Out.lapp "go.GoType.StructType" [fdsArg]

/-- `TypeGetDependencies`: the names of the package's defined types that the definition `t`
mentions through type arguments, struct fields and array elements (breadth first). -/
def typeDeps (path : String) (t : Ty) : List String := Id.run do
  let mut q : List Ty := [t.unaliasTop]
  let mut out : List String := []
  -- each step removes one type from the queue and adds its parts, which are smaller
  for _ in List.range 100000 do
    match q with
    | [] => break
    | t :: rest =>
      q := rest
      match t with
      | .named p n as =>
        if p == path then out := out ++ [n]
        q := q ++ as
      | .struct fs _ => q := q ++ fs.map fun (.mk _ ft _ _) => ft
      | .array _ e => q := q ++ [e]
      | _ => pure ()
  out

/-- `ToposortSeq`: the names in an order where each comes after its dependencies (`deps`),
depth first in the order of `names`; `none` on a cycle (with it). -/
def toposort (names : List String) (deps : String → List String) : Except (List String) (List String) := do
  let rec visit : Nat → String → List String → List String × List String → Except (List String) (List String × List String)
    | 0, _, path, _ => throw path
    | fuel + 1, v, path, (visited, out) => do
      if visited.contains v then return (visited, out)
      if path.contains v then throw path
      let mut acc := (visited, out)
      for d in deps v do
        acc ← visit fuel d (path ++ [v]) acc
      pure (acc.1 ++ [v], acc.2 ++ [v])
  let mut acc : List String × List String := ([], [])
  for v in names do
    acc ← visit (names.length + 1) v [] acc
  pure acc.2

end File

/-- `util.AnonStructsByValue`: the unnamed struct types with fields whose values are part of
a value of type `t`, each after those its own fields reach. -/
def anonStructsByValue : Ty → List Ty
  | .alias _ _ _ t => anonStructsByValue t
  | .named _ _ as => anonStructsByValueList as
  | .array _ e => anonStructsByValue e
  | t@(.struct fs _) => anonStructsByValueFields fs ++ (if fs.isEmpty then [] else [t])
  | _ => []
termination_by structural t => t
where
  anonStructsByValueList : List Ty → List Ty
    | [] => []
    | t :: ts => anonStructsByValue t ++ anonStructsByValueList ts
  termination_by structural ts => ts
  anonStructsByValueFields : List Go.Field → List Ty
    | [] => []
    | .mk _ t _ _ :: fs => anonStructsByValue t ++ anonStructsByValueFields fs
  termination_by structural fs => fs

/-- `util.AnonStructsInDef` -/
def anonStructsInDef : Ty → List Ty
  | .struct fs _ => fs.flatMap fun (.mk _ t _ _) => anonStructsByValue t
  | t => anonStructsByValue t

mutual
/-- `toLeanTypeP`: the Lean type modeling the values of `t` (type parameters `T` as `T'` if
`primed`). It registers the unnamed struct types it meets (`anonStructOf`). -/
def toLeanType (primed : Bool) : Ty → M String
  | .alias _ _ _ t => toLeanType primed t
  | .basic k => match k with
    | .uint64 | .int64 | .uint | .int | .float64 | .uintptr => pure "w64"
    | .uint32 | .int32 | .float32 => pure "w32"
    | .uint16 | .int16 => pure "w16"
    | .uint8 | .int8 => pure "w8"
    | .bool => pure "Bool"
    | .string | .untypedString => pure "GoString"
    | .unsafePointer => pure "Loc"
    | _ => unsupported "Unknown basic type"
  | .slice _ => pure "GoSlice"
  | .array n e => do pure ("(GoArray " ++ (← toLeanType primed e) ++ " " ++ natStr n ++ ")")
  | .pointer _ => pure "Loc"
  | .func _ _ _ => pure "GoFunc"
  | .interface _ _ _ _ => pure "GoInterface"
  | .map _ _ => pure "GoMap"
  | .chan _ _ => pure "GoChan"
  | .named p n args => do
    -- a package's own types rooted too, so that no field projection shadows them (#640)
    let base := if p == "" then File.universeType n
      else quote (pkgRef p) ++ "." ++ leanIdent n
    if args.isEmpty then pure base
    else pure ("(" ++ base ++ " " ++ " ".intercalate (← toLeanTypes primed args) ++ ")")
  | .typeParam n i =>
    let p := Out.typeParamName n i
    pure (if primed then leanIdent (File.typeParamValue p) else leanIdent p)
  | .struct [] _ => pure "Unit"
  | t@(.struct fs key) => do
    let _ ← glangType t
    let ps := anonStructParams (.struct fs key)
    let name := leanIdent (anonStructName key)
    if ps.isEmpty then pure name
    else pure ("(" ++ name ++ " " ++ " ".intercalate (ps.map fun (n, i) =>
      let p := Out.typeParamName n i
      if primed then leanIdent (File.typeParamValue p) else leanIdent p) ++ ")")
  | _ => unsupported "Unknown type"
termination_by structural t => t
def toLeanTypes (primed : Bool) : List Ty → M (List String)
  | [] => pure []
  | t :: ts => do pure ((← toLeanType primed t) :: (← toLeanTypes primed ts))
termination_by structural ts => ts
end

/-- `leanStructureDecl`: the structure `ns` (type parameters `params`) modeling the values of
the struct type with fields `fs`, and its zero value. -/
def structureDecl (ns : String) (params : List String) (fs : List Go.Field) : M String := do
  let typeBinders := File.typeParamBinders params "Type"
  let sep := if typeBinders != "" then " " else ""
  let mut s := "structure " ++ ns ++ " [GooseExts]" ++ sep ++ typeBinders ++ " where\n  mk ::\n"
  let mut i := 0
  for .mk n t _ _ in fs do
    s := s ++ "  " ++ quoteComponent (File.recordProjection i n) ++ " : " ++ (← toLeanType false t) ++ "\n"
    i := i + 1
  let zvBinders := if params.isEmpty then "" else
    " " ++ File.implicitOf typeBinders ++ String.join (params.map fun p => " [ZeroVal " ++ leanIdent p ++ "]")
  pure (s ++ "\nnoncomputable instance " ++ ns ++ ".zero_val [GooseExts]" ++ zvBinders ++ " : ZeroVal " ++
    File.applied ns params ++ " :=\n  ⟨" ++ ns ++ ".mk" ++ String.join (fs.map fun _ => " zeroValDef") ++ "⟩")

/-- `structFieldAssumptions`: the `StructFieldGet` and `StructFieldSet` steps of the fields of a
struct type whose values `valTy` models and whose `go.GoType` is `implTy`. -/
def structFieldAssumptions (fs : List Go.Field) (valTy implTy goBinders valBinders : String) :
    M (List (String × String)) := do
  let mut out := []
  let mut i := 0
  for .mk n t _ _ in fs do
    let fname := fieldName i n
    let proj := quoteComponent (File.recordProjection i n)
    let fieldTy ← toLeanType true t
    let xb := goBinders ++ (if valBinders != "" then " " ++ valBinders else "")
    let xb := if xb != "" then xb ++ " " else xb
    out := out ++ [
      ("get_" ++ fname, "∀ " ++ xb ++ "(x : " ++ valTy ++ "), go.IsGoStepPureDetTagged under (StructFieldGet " ++
        implTy ++ " " ++ goStringLit fname ++ ") #x (Val #(x." ++ proj ++ "))"),
      ("set_" ++ fname, "∀ " ++ xb ++ "(x : " ++ valTy ++ ") (y : " ++ fieldTy ++
        "), go.IsGoStepPureDetTagged under (StructFieldSet " ++ implTy ++ " " ++ goStringLit fname ++
        ") (PairV #x #y) (Val #(({ x with " ++ proj ++ " := y } : " ++ valTy ++ ")))")]
    i := i + 1
  pure out

/-- The binders of a `type_repr` field: the type parameters, as `go.GoType`s and as Lean types,
with their zero values and representations. -/
def typeReprBinders (params : List String) : String :=
  if params.isEmpty then "" else
    File.typeParamBinders params "go.GoType" ++ " " ++ File.typeParamBinders (File.primed params) "Type" ++
      String.join (params.map fun p =>
        " [ZeroVal " ++ leanIdent (File.typeParamValue p) ++ "] [TypeRepr " ++ leanIdent p ++ " " ++
          leanIdent (File.typeParamValue p) ++ "]")

/-- `methodAxiomatized`: the method `sel` of the method set of the type `typeName` has no
`MethodUnfold` (the config axiomatizes `T.m`, and, for a promoted method, its declaration
`U.m`). -/
def methodAxiomatized (cfg : Go.Config) (typeName : String) (sel : Go.MethodSel) : Bool :=
  if cfg.action (typeName ++ "." ++ sel.name) != .axiomatize then false
  else if sel.index.length > 1 && sel.recvName != "" then cfg.action (sel.recvName ++ "." ++ sel.name) == .axiomatize
  else true

/-- `leanMethodSet`: the entries `(id, some sig)` of a method set, `none` for a signature goose
does not support. -/
def leanMethodSet (nm : Out.Naming) (tps : List String) (ms : List Go.MethodSel) : M String := do
  let mut es := []
  for m in ms do
    let sig ← tryCatch (do
        let c ← read
        let spell := c.spellOut || typeNameable c m.sig
        let t ← withReader (fun c => { c with spellOut := !spell || c.spellOut }) (glangType m.sig)
        match t with
        | .func s => pure ("(some " ++ Out.Signature.toLean tps nm s ++ ")")
        | _ => nope "a method signature that is not a function type")
      (fun _ => pure "none")
    es := es ++ ["(" ++ goStringLit m.id ++ ", " ++ sig ++ ")"]
  pure ("[" ++ ", ".intercalate es ++ "]")

/-- `namedTypeLeanPropClassDecl`: the class `T.TypeAssumptions` of assumptions about the defined
type `spec` (its representation, underlying type, field steps and method sets), and its number
of fields. -/
def typeAssumptions (nm : Out.Naming) (spec : Go.TypeSpec) : M (String × Nat) := do
  let c ← read
  let cfg := c.pkg.config
  let path := c.pkg.path
  let typeName := spec.name
  let params := File.tpNames spec.typeParams
  let tps := spec.typeParams
  let descName := typeDesc typeName
  let implName := leanIdent (toIdent typeName ++ "'underlying")
  let goBinders := File.typeParamBinders params "go.GoType"
  let valBinders := File.typeParamBinders (File.primed params) "Type"
  let implTy := File.applied implName params
  let ty := File.applied descName params
  let valTy := File.applied (leanIdent typeName) (File.primed params)
  let isStruct := match spec.defn with | .struct _ _ => true | _ => false
  let mut fields : List (String × String) := []
  if isStruct || cfg.action typeName == .axiomatize then
    fields := fields ++ [("type_repr", File.forall_ (typeReprBinders params) ("go.TypeReprUnderlying " ++ implTy ++ " " ++ valTy))]
  fields := fields ++ [("underlying", File.forall_ goBinders ("go.UnderlyingDirectedEq " ++ ty ++ " " ++ implTy))]
  if cfg.action typeName == .axiomatize then
    fields := fields ++ [("isUnderlying", File.forall_ goBinders ("go.IsUnderlying " ++ implTy ++ " " ++ implTy))]
  if cfg.action typeName == .translate then
    if let .struct fs _ := spec.defn then
      fields := fields ++ (← structFieldAssumptions fs valTy implTy goBinders valBinders)
  let ptrTy := "(go.GoType.PointerType " ++ ty ++ ")"
  fields := fields ++ [("method_set", File.forall_ goBinders ("go.MethodSetIs " ++ ty ++ " " ++ (← leanMethodSet nm tps spec.methodSet))),
    ("ptr_method_set", File.forall_ goBinders ("go.MethodSetIs " ++ ptrTy ++ " " ++ (← leanMethodSet nm tps spec.ptrMethodSet)))]
  if !spec.isInterface then
    -- the struct type whose fields a promoted method is reached through
    let structFields ← do
      match ← underlying spec.defn with
      | .struct fs _ => pure fs
      | _ => pure []
    let selfTy : Out.GoType := .named (path ++ "." ++ typeName) ((List.range params.length).map .tparam)
    let methodName (m : Go.MethodSel) : String :=
      if m.origin != "" && recovering c.pkg m.origin then m.name ++ "'deferred" else m.name
    let methodImpl (name : String) : String :=
      File.applied (leanIdent (typeName ++ "." ++ name ++ ".impl")) params
    let field (m : Go.MethodSel) : M Go.Field := match m.index.head? >>= (structFields[·]?) with
      | some f => pure f
      | none => nope "type with embedded method should be a struct"
    for m in spec.methodSet do
      if methodAxiomatized cfg typeName m then continue
      let name := methodName m
      let impl ← if m.index.length ≤ 1 then pure (methodImpl name) else do
        let .mk fname ft _ _ ← field m
        let v : Out.Val := .recV .anon (.named "$r") (.app (.instr (.methodResolve (← glangType ft) name))
          (.app (.instr (.structFieldGet selfTy fname)) (.var "$r")))
        pure (v.toLean tps nm)
      fields := fields ++ [(name ++ "_unfold", File.forall_ goBinders
        ("MethodUnfold " ++ ty ++ " " ++ goStringLit name ++ " " ++ File.lparenS impl))]
    for m in spec.ptrMethodSet do
      if methodAxiomatized cfg typeName m then continue
      let name := methodName m
      let impl ← if m.index.length ≤ 1 then do
          if m.recvPtr then pure (methodImpl name) else
            let v : Out.Val := .recV .anon (.named "$r") (.app (.instr (.methodResolve selfTy name))
              (.app (.instr (.load selfTy)) (.var "$r")))
            pure (v.toLean tps nm)
        else do
          let .mk fname ft _ _ ← field m
          let mut fieldTy : Ty := .pointer ft
          let mut fieldExpr : Out.Expr := .app (.instr (.structFieldRef selfTy fname)) (.var "$r")
          if let .pointer _ := ft then
            fieldExpr := .app (.instr (.load (← glangType ft))) fieldExpr
            fieldTy := ft
          let elem := match fieldTy with | .pointer e => e | t => t
          if let .interface _ _ _ _ ← underlying elem then
            fieldTy := elem
            fieldExpr := .app (.instr (.load (← glangType elem))) fieldExpr
          let v : Out.Val := .recV .anon (.named "$r") (.app (.instr (.methodResolve (← glangType fieldTy) name)) fieldExpr)
          pure (v.toLean tps nm)
      fields := fields ++ [("ptr_" ++ name ++ "_unfold", File.forall_ goBinders
        ("MethodUnfold " ++ ptrTy ++ " " ++ goStringLit name ++ " " ++ File.lparenS impl))]
  pure (File.leanClass (encodedName (typeName ++ "_Assumptions")) (" [GooseExts] " ++ File.classParams) fields,
    fields.length)

/-- The names of a declaration's type parameters, by index, from a list of `(name, index)`. -/
def tpsOf (ps : List (String × Nat)) : List String :=
  let n := ps.foldl (fun m (_, i) => max m (i + 1)) 0
  (List.range n).map fun i => ((ps.find? (·.2 == i)).map (·.1)).getD "_"

/-- `anonStructDecls`: the structure and `TypeAssumptions` class of the unnamed struct type `a`,
after those of the unnamed struct types its values contain; nothing if already emitted. -/
def anonStructDecls (a : AnonStruct) (emitted : List String) : Nat → M (List Decl × List String)
  | 0 => nope "unnamed struct types nested too deep"
  | fuel + 1 => do
    if emitted.contains a.name then return ([], emitted)
    let mut emitted := emitted ++ [a.name]
    let mut decls : List Decl := []
    let fs := match a.ty with | .struct fs _ => fs | _ => []
    for .mk _ ft _ _ in fs do
      for s in anonStructsByValue ft do
        if let .struct _ key := s then
          if let some b := (← get).anonStructs.find? (·.key == key) then
            let (ds, e) ← anonStructDecls b emitted fuel
            decls := decls ++ ds
            emitted := e
    let params := a.params.map fun (n, i) => Out.typeParamName n i
    let ns := leanIdent a.name
    let body ← if a.axiomatized then pure (File.opaqueTypeDecl ns params) else structureDecl ns params fs
    decls := decls ++ [.verbatim body]
    let goBinders := File.typeParamBinders params "go.GoType"
    let valBinders := File.typeParamBinders (File.primed params) "Type"
    let implTy := File.applied (leanIdent (a.name ++ "'underlying")) params
    let valTy := File.applied ns (File.primed params)
    let mut fields := [("type_repr", File.forall_ (typeReprBinders params) ("go.TypeReprUnderlying " ++ implTy ++ " " ++ valTy))]
    if !a.axiomatized then
      fields := fields ++ (← structFieldAssumptions fs valTy implTy goBinders valBinders)
    decls := decls ++ [.typeClass (File.leanClass (encodedName (a.name ++ "_Assumptions")) (" [GooseExts] " ++ File.classParams) fields) fields.length]
    pure (decls, emitted)

/-- `anonStructTypeDecls`: the field list and `go.GoType` of the unnamed struct type `a`. -/
def anonStructTypeDecls (nm : Out.Naming) (a : AnonStruct) : List Decl :=
  let params := a.params.map fun (n, i) => Out.typeParamName n i
  [.verbatim (File.fdsDecl a.name params ("[" ++ ",\n".intercalate (Out.FieldDecl.toLeanList (tpsOf a.params) nm a.fields) ++ "]")),
   .verbatim (File.structImplDecl a.name a.name params)]

/-- `namedTypeSemanticsDecl`: the Lean type modeling the values of the defined type `spec`, its
field list and underlying type, and its `TypeAssumptions` class. -/
def namedTypeSemantics (nm : Out.Naming) (spec : Go.TypeSpec) : M (List Decl) := do
  let c ← read
  let cfg := c.pkg.config
  let name := spec.name
  let params := File.tpNames spec.typeParams
  let ns := leanIdent name
  let mut decls : List Decl := []
  -- namedTypeModelDecl
  if cfg.action name != .trust then
    let model ← match cfg.action name with
      | .axiomatize => pure (File.opaqueTypeDecl ns params)
      | .translate => match spec.defn with
        | .struct fs _ => structureDecl ns params fs
        | t => do
          let typeBinders := File.typeParamBinders params "Type"
          pure ("abbrev " ++ ns ++ " [GooseExts]" ++ (if typeBinders != "" then " " else "") ++ typeBinders ++
            " : Type := " ++ (← toLeanType false t))
      | _ => pure ""
    decls := decls ++ [.verbatim model]
  -- namedTypeImplDecl
  if cfg.action name == .translate then
    match spec.defn with
    | .struct fs _ =>
      let mut ofs : List Out.FieldDecl := []
      let mut i := 0
      for .mk n t e _ in fs do
        let gt ← glangType t
        ofs := ofs ++ [if e then .embedded (fieldName i n) gt "" else .field (fieldName i n) gt ""]
        i := i + 1
      decls := decls ++ [.verbatim (File.fdsDecl name params ("[" ++ ",\n".intercalate (Out.FieldDecl.toLeanList spec.typeParams nm ofs) ++ "]")),
        .verbatim (File.structImplDecl (toIdent name) name params)]
    | t => decls := decls ++ [.typeDecl (toIdent name ++ "'underlying") spec.typeParams (some (← glangType t)) false]
  let (cls, n) ← typeAssumptions nm spec
  pure (decls ++ [.typeClass cls n])

/-- `typeDecl`: the descriptor of a defined type (and it made irreducible), or the descriptor of
an alias; for an axiomatized defined type, its opaque underlying type. -/
def typeDecl (spec : Go.TypeSpec) : M (List Decl × List Decl) := do
  let c ← read
  let cfg := c.pkg.config
  if spec.isAlias then
    -- aliasDecl: the type it denotes, written as before the package's aliases, with the types
    -- this translation cannot name spelled out; opaque if goose cannot translate it and the
    -- config does not translate the alias
    let tr := withReader (fun c => { c with beforeAliases := true, spellOut := true }) (glangType spec.target)
    let body ← if cfg.action spec.name != .translate then tryCatch (some <$> tr) (fun _ => pure none)
      else some <$> tr
    return ([], [.typeDecl spec.name spec.typeParams body true])
  let n := spec.typeParams.length
  let named : List Decl := [
    .typeDecl spec.name spec.typeParams (some (.namedLit (c.pkg.path ++ "." ++ spec.name) ((List.range n).map .tparam))) false,
    .verbatim ("attribute [irreducible] " ++ typeDesc spec.name)]
  let ps := File.tpNames spec.typeParams
  let ax : List Decl := if cfg.action spec.name == .axiomatize then
      [.axiom_ (toIdent spec.name ++ "'underlying")
        (if ps.isEmpty then "go.GoType" else "∀ (" ++ " ".intercalate (ps.map leanIdent) ++ " : go.GoType), go.GoType")]
    else []
  pure (named, ax)

/-- `packagePropClass`'s declarations of the types (each defined type's after those of the types
it depends on, the unnamed struct types after those they contain), and then the package's
`Assumptions` class's type fields. -/
def typeSemantics (nm : Out.Naming) (specs : List Go.TypeSpec) : M (List Decl × List (String × String)) := do
  let c ← read
  let cfg := c.pkg.config
  let deps (n : String) : List String :=
    match specs.find? (·.name == n) with
    | some s => if cfg.action n == .axiomatize then [] else
        (File.typeDeps c.pkg.path s.defn).filter fun d => specs.any (·.name == d)
    | none => []
  let order ← match File.toposort (specs.map (·.name)) deps with
    | .ok o => pure o
    | .error cyc => unsupported ("cycle: " ++ "-> ".intercalate cyc)
  let mut decls : List Decl := []
  let mut emitted : List String := []
  for n in order do
    let some spec := specs.find? (·.name == n) | continue
    let tdecls ← namedTypeSemantics nm spec
    if cfg.action n == .translate then
      for s in anonStructsInDef spec.defn do
        if let .struct _ key := s then
          if let some a := (← get).anonStructs.find? (·.key == key) then
            let (ds, e) ← anonStructDecls a emitted 1000
            decls := decls ++ ds
            emitted := e
    decls := decls ++ tdecls
  -- the rest of the unnamed struct types (the list grows as their fields are translated)
  let mut i := 0
  for _ in List.range 100000 do
    let some a := (← get).anonStructs[i]? | break
    let (ds, e) ← anonStructDecls a emitted 1000
    decls := decls ++ ds
    emitted := e
    i := i + 1
  let fields := (specs.map fun s => (s.name ++ "_instance", encodedName (s.name ++ "_Assumptions"))) ++
    ((← get).anonStructs.map fun a => (a.name ++ "_instance", encodedName (a.name ++ "_Assumptions")))
  pure (decls, fields)

/-- `util.ExtendFilter` (`translate_types`): the axiomatized defined types of the package whose
values goose can give Lean types (`typeTranslatability`; not structs with
`translate_types_except_structs`), but for those on a cycle of translated types through type
arguments, removed one at a time (the first met, by name), as goose does. -/
def extendedNames (pkg : Go.Package) : List String := Id.run do
  let cfg := { pkg.config with extraTranslated := [] }
  if !cfg.translateTypes then return []
  let ctx : Ctx := { pkg }
  let mut names : List String := []
  for td in pkg.allTypes do
    if cfg.action td.name != .axiomatize || !td.named then continue
    let isStruct := match td.defn with | .struct _ _ => true | _ => false
    if valueTranslatable ctx true td.defn && !(isStruct && cfg.translateTypesExceptStructs) then
      if !names.contains td.name then names := names ++ [td.name]
  let specOf (n : String) : Option Go.TypeDef := (pkg.allTypes.filter (·.name == n)).getLast?
  -- remove the types on a cycle through type arguments, one at a time
  for _ in List.range (names.length + 1) do
    let isTr (n : String) : Bool := names.contains n || cfg.action n == .translate
    let sorted := names.toArray.qsort (· < ·) |>.toList
    -- depth first, as `visit`; `state`: the names done, and on the stack
    let rec visit : Nat → String → List String → List String → Option String × List String
      | 0, _, _, done => (none, done)
      | fuel + 1, n, stack, done =>
        if !isTr n || done.contains n then (none, done)
        else if stack.contains n then (some n, done)
        else
          let deps := match specOf n with
            | some s => File.typeDeps pkg.path s.defn
            | none => []
          let r := deps.foldl (fun (acc : Option String × List String) m =>
            match acc.1 with
            | some _ => acc
            | none => visit fuel m (stack ++ [n]) acc.2) (none, done)
          match r.1 with
          | some c => (some c, r.2)
          | none => (none, r.2 ++ [n])
    let mut onCycle : Option String := none
    let mut done : List String := []
    for n in sorted do
      let (c, d) := visit (pkg.allTypes.length + 2) n [] done
      done := d
      if c.isSome then onCycle := c; break
    match onCycle with
    | some c => if names.contains c then names := names.erase c else break
    | none => break
  return names

/-- `varAction`: a blank variable is skipped by its position, any other by its name. -/
def varAction (cfg : Go.Config) (v : Go.VarName) : Action :=
  if v.name == "_" && (cfg.skipReason v.blankName).isSome then .skip else cfg.action v.name

/-! ## The checks goose makes of its input (`goose/skip.go`, `goose/layout.go`) -/

/-- `blankNameRx`: `_@file.go:L`. -/
def blankNameOk (n : String) : Bool :=
  match (n.drop 2).toString.splitOn ":" with
  | [f, l] => n.startsWith "_@" && f.endsWith ".go" && f.length > 3 &&
      !(f.any fun c => c == '/' || c == ':' || c == '@') && !l.isEmpty && l.all Char.isDigit &&
      !l.startsWith "0"
  | _ => false

/-- `checkSkipConfig`: the errors of the package's skip entries, those its config alone shows
(`FilterConfig.CheckSkip`) and those that need the package. -/
def checkSkipConfig (pkg : Go.Package) : List String := Id.run do
  let cfg := pkg.config
  let cerr (m : String) : String := s!"goose config of {pkg.path}: {m}"
  let mut errs : List String := []
  let mut seen : List String := []
  let mut i := 0
  for (names, reason) in cfg.skipEntries do
    i := i + 1
    if names.isEmpty then errs := errs ++ [cerr s!"skip entry {i} has no names"]
    if reason.trimAscii.isEmpty then
      errs := errs ++ [cerr s!"skip entry {i} ({", ".intercalate names}) has no reason: say why not running the initializers is unobservable"]
    for n in names do
      let e? : Option String :=
        if n == "" then some s!"skip entry {i} has an empty name"
        else if n == "_" then some "skip name \"_\": list each blank variable by its position, \"_@file.go:L\", with its own reason"
        else if n.startsWith "_@" && !blankNameOk n then
          some s!"skip name {goQuote n}: a blank variable is named \"_@file.go:L\" (the base name of its Go file and its line)"
        else if n.any (fun c => c == '*' || c == '!') then some s!"skip name {goQuote n} is a pattern: skip names are exact identifiers"
        else if seen.contains n then some s!"skip name {goQuote n} is listed twice"
        else if cfg.translate.contains n then some s!"skip name {goQuote n} is also listed in translate"
        else if cfg.trusted.contains n then some s!"skip name {goQuote n} is also listed in trusted"
        else none
      if let some e := e? then errs := errs ++ [cerr e]
      seen := seen ++ [n]
  if !errs.isEmpty then return errs
  let specs := pkg.decls.flatMap fun | .vars ss => ss | _ => []
  -- the blank package variables, by skip name, in source order, with their declarations
  let mut blanks : List (String × String) := []
  for s in specs do
    for v in s.names do
      if v.name == "_" && (blanks.lookup v.blankName).isNone then blanks := blanks ++ [(v.blankName, s.source)]
  let vars := specs.flatMap fun s => (s.names.map (·.name)).filter (· != "_")
  let mut skipsBlank := false
  for (names, _) in cfg.skipEntries do
    for n in names do
      if n.startsWith "_@" then
        skipsBlank := true
        if (blanks.lookup n).isNone then
          errs := errs ++ [cerr s!"skip name {goQuote n}: the package has no blank package variable there (moved or removed?): review the package's blank variables and list each by its current position"]
      else if !vars.contains n then
        errs := errs ++ [cerr s!"skip name {goQuote n} is not a package-level variable of the package"]
  if skipsBlank then
    for (b, src) in blanks do
      if (cfg.skipReason b).isNone then
        errs := errs ++ [cerr s!"the blank package variable {b} ({src}) is not listed in a skip entry: the package skips blank variables, so each one is listed by its position with its own reason; review it and add it (a new or moved blank variable needs review)"]
  for init in pkg.initOrder do
    let skipped := init.lhs.filter (varAction cfg · == .skip)
    let kept := init.lhs.filter (varAction cfg · != .skip)
    if !skipped.isEmpty && !kept.isEmpty then
      errs := errs ++ [s!"unsupported: the initializer of {", ".intercalate (init.lhs.map (·.name))} is only partly skipped (skipped: {", ".intercalate (skipped.map (·.name))}; not skipped: {", ".intercalate (kept.map (·.name))}): skip all of its variables or none"]
  errs

/-- `Models.LayoutChanged`: a type whose layout a Go model changes that `t` contains by value
(through named types' type arguments and underlying types, struct fields, array elements). -/
def layoutChanged (ctx : Ctx) : Nat → Ty → Option String
  | 0, _ => none
  | fuel + 1, t => match t.unaliasTop with
    | t@(.named p n args) =>
      let name := p ++ "." ++ n
      if p != "" && ctx.pkg.layoutModelled.contains name then some name
      else (args.findSome? (layoutChanged ctx fuel)).orElse fun _ =>
        match underlyingIn ctx t with
        | .ok u => layoutChanged ctx fuel u
        | .error _ => none
    | .struct fs _ => fs.findSome? fun (.mk _ ft _ _) => layoutChanged ctx fuel ft
    | .array _ e => layoutChanged ctx fuel e
    | _ => none

/-- `checkModelLayouts` and `checkModelDecls`: `unsafe.Sizeof`, `Alignof` and `Offsetof` of a
type a Go model changes the layout of, and a type declared over one (`type M N`). -/
def checkModelLayouts (pkg : Go.Package) : List String := Id.run do
  let ctx : Ctx := { pkg }
  let mut errs : List String := []
  for q in pkg.layoutQueries do
    if let some n := layoutChanged ctx 64 q.ty then
      errs := errs ++ [s!"{q.pos}: unsupported: unsafe.{q.builtin} of a type containing {n}, whose layout its Go model changes (Go's value is gc's layout of the real type)"]
  let rhs : List (String × String) := pkg.allTypes.filterMap fun td =>
    if !td.named then none else match td.defn.unaliasTop with
      | .named p n _ => some (pkg.path ++ "." ++ td.name, p ++ "." ++ n)
      | _ => none
  for td in pkg.allTypes do
    let own := pkg.path ++ "." ++ td.name
    let some r := (if td.named then rhs.lookup own else none) | continue
    if pkg.layoutModelled.contains own then continue
    if td.pkgLevel && pkg.config.action td.name == .skip then continue
    let mut o := r
    let mut seen : List String := []
    for _ in List.range (rhs.length + 1) do
      if seen.contains o then break
      seen := seen ++ [o]
      if pkg.layoutModelled.contains o then
        errs := errs ++ [s!"{td.pos}: unsupported: type {td.name} declared over {o}, whose layout its Go model changes (Go's underlying type is the real type's)"]
        break
      match rhs.lookup o with
      | some o' => o := o'
      | none => break
  errs

/-- What the declaration level needs of each function of the package (`ctx.functions`). -/
structure FileFunc where
  /-- `funcDeclName`: its name, `init.<i>` for an `init` function -/
  name : String
  typeParams : List String
  recovering : Bool

/-- `funcDeclName`: the name of a function or method declaration. -/
def Go.FuncDecl.declName (d : Go.FuncDecl) : String := d.goName

/-- `initAction`: an initializer is skipped, translated, or (each of its variables trusted or
axiomatized) run as its variables' `X.init`s. -/
def initAction (cfg : Go.Config) (init : Go.Initializer) : Except String Action :=
  let act (v : Go.VarName) : Action := match varAction cfg v with
    | .trust => Action.axiomatize
    | a => a
  let acts := (init.lhs.map act).eraseDups
  match acts with
  | [a] => pure a
  | as => if as.contains .skip then pure .skip else
    let names (a : Action) := ", ".intercalate ((init.lhs.filter (act · == a)).map (·.name))
    throw ("unsupported: the initializer of " ++ ", ".intercalate (init.lhs.map (·.name)) ++
      " is only partly translated (translated: " ++ names .translate ++ "; trusted or axiomatized: " ++
      names .axiomatize ++ "): translate all of its variables or none")

/-- The step of `initialize'` that runs a translated initializer, then `k` (`finalExtraDecls`):
evaluate the right-hand side, convert each value, store each into its variable. -/
def initStep (init : Go.Initializer) (k : Option Out.Expr) : M Out.Expr := do
  if let [v] := init.lhs then
    if let some m ← ModelCheck.packageVar v.name init.rhs then unsupported m
  let path := (← read).pkg.path
  let n := init.lhs.length
  let mut e := k
  for i in (List.range n).reverse do
    let v := init.lhs.getD i default
    if v.name != "_" then
      e := some (doSeq (store (← glangType v.ty) (Out.instrApp (.globalVarAddr (path ++ "." ++ v.name)) .unit)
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

/-- Run `m` from state `st`; on success, its result and the new state. -/
def runM {α : Type} (ctx : Ctx) (st : St) (m : M α) : Except String (α × St) := (m.run ctx).run st

/-- The translation of a whole package: its generated file (`Out.Package.decls`), and each
declaration Lean goose could not translate, with why. -/
def translateFile (pkg : Go.Package) : Result := Id.run do
  -- the names `translate_types` adds to the translated ones
  let pkg := { pkg with config := { pkg.config with extraTranslated := extendedNames pkg } }
  -- a package whose skip entries are wrong is not translated
  let skipErrs := checkSkipConfig pkg
  if !skipErrs.isEmpty then
    return { pkg := { path := pkg.path, funcs := [] }, failures := skipErrs.map ("", ·) }
  -- the package-level names, which a function's local type may not reuse
  let scopeNames : List String := pkg.decls.flatMap fun
    | .func f => if f.recv.isNone && !f.isInit then [f.name] else []
    | .consts ss => ss.flatMap fun s => s.names.map (·.name)
    | .vars ss => ss.flatMap fun s => s.names.map (·.name)
    | .types ss => ss.map (·.name)
    | .unsupported _ _ => []
  let mut localNames : List String := []
  let ctx : Ctx := { pkg }
  let cfg := pkg.config
  let path := pkg.path
  let nm := Out.fileNaming path (pkg.imports.map (·.path))
  -- `imports`: the config keeps an import by the path its spec writes
  let imports := pkg.imports.filter fun i => cfg.shouldImport (if i.spec == "" then i.path else i.spec)
  let mut st : St := {}
  let mut typeNamedDecls : List Decl := []
  let mut typeAliasDecls : List Decl := []
  let mut namedSpecs : List Go.TypeSpec := []
  let mut constDecls : List Decl := []
  let mut varDecls : List Decl := []
  let mut funcDecls : List Decl := []
  let mut implDecls : List Decl := []
  let mut funcs : List Out.Func := []
  let mut functions : List FileFunc := []
  let mut failures : List (String × String) := []
  let mut globalVars : List Go.VarName := []
  let mut trustedNoInit : List String := []
  let mut skipped : List (String × String × String) := []
  for d in pkg.decls do
    match d with
    | .types specs =>
      for s in specs do
        match runM ctx st (typeDecl s) with
        | .ok ((n, a), st') =>
          st := st'
          typeNamedDecls := typeNamedDecls ++ n
          typeAliasDecls := typeAliasDecls ++ a
          if !s.isAlias then namedSpecs := namedSpecs ++ [s]
        | .error e => failures := failures ++ [(s.name, e)]
    | .func f =>
      let name := f.declName
      let rec_ := recovering pkg name
      if f.recv.isNone then
        funcDecls := funcDecls ++ [.goString "" name (path ++ "." ++ name)]
        if rec_ then
          funcDecls := funcDecls ++ [.goString "" (name ++ "'deferred") (path ++ "." ++ name ++ "'deferred")]
        functions := functions ++ [{ name, typeParams := f.typeParams.map (·.name), recovering := rec_ }]
      if cfg.action name != .translate then continue
      -- a function's local type must be unique in the package, and not in a generic function
      let mut bad : Option String := none
      for s in f.localTypes do
        if bad.isSome then break
        if !f.typeParams.isEmpty then bad := some s!"unsupported: local type {s.name} in a generic function"
        else if localNames.contains s.name || scopeNames.contains s.name then
          bad := some s!"unsupported: local type {s.name}: the name is not unique in the package"
        localNames := localNames ++ [s.name]
      if let some e := bad then
        failures := failures ++ [(name, e)]
        continue
      -- the types declared in the function, as package-level types
      for s in f.localTypes do
        match runM ctx st (typeDecl s) with
        | .ok ((n, a), st') =>
          st := st'
          typeNamedDecls := typeNamedDecls ++ n
          typeAliasDecls := typeAliasDecls ++ a
          if !s.isAlias then namedSpecs := namedSpecs ++ [s]
        | .error e => failures := failures ++ [(s.name, e)]
      match runM ctx st (funcDecl f) with
      | .ok (o, st') =>
        st := st'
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
            match runM ctx st (constantLiteral c.info.ty (c.info.val.getD (.unsupported "")) c.info.bits) with
            | .ok (.val v, _) => constDecls := constDecls ++ [.constVal (if isFirst then s.comment else "") c.name v]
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
    -- a function named `_` is not translated (`funcDecl`)
    | .unsupported "function _" _ => pure ()
    | .unsupported w _ => failures := failures ++ [("", w)]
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
      let names := ", ".intercalate (init.lhs.map (·.name))
      let file := match init.lhs.head? with
        | some v => (((v.blankName.drop 2).toString.splitOn ":").head!)
        | none => ""
      match runM { ctx with curDecl := "the initializer of " ++ names, file } st (initStep init e) with
      | .ok (k, st') =>
        e := some k
        st := st'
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
    match runM ctx st (glangType v.ty) with
    | .ok (t, st') =>
      st := st'
      body := doSeq (call (.prim (.globalAlloc (path ++ "." ++ v.name) t)) []) (some body)
    | .error err => failures := failures ++ [(v.name, err)]
  let initV := vLam [] (.app (.prim (.packageInit path)) (lam [] (.app (.prim .exceptionDo) body)))
  let initDecl : Decl := .func "" "initialize'" [] initV
  -- packagePropClass
  let mut typeDecls : List Decl := []
  let mut typeFields : List (String × String) := []
  match runM ctx st (typeSemantics nm namedSpecs) with
  | .ok ((ds, fs), st') =>
    typeDecls := ds
    typeFields := fs
    st := st'
  | .error err => failures := failures ++ [("the package's types", err)]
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
  let assumptions := File.leanClass "Assumptions" (" [GooseExts] " ++ File.classParams)
    (typeFields ++ funcFields ++ impFields)
  let finalDecls : List Decl := skippedDecl path skipped ++ [.verbatim info] ++ blankAxiom ++
    [initDecl] ++ typeDecls ++ [.pkgClass assumptions]
  -- goose's checks of what the Go models change
  failures := failures ++ (checkModelLayouts pkg).map ("", ·)
  -- `anonStructOf`: two unnamed struct types with one name
  for a in st.anonStructs do
    if let some b := st.anonStructs.find? (fun b => b.name == a.name && b.key != a.key) then
      failures := failures ++ [(a.name, s!"goose bug or invalid input: unnamed struct types {a.key} and {b.key} have the same name {a.name}")]
  let anonTypeDecls := st.anonStructs.flatMap (anonStructTypeDecls nm)
  pure { pkg := { path, name := pkg.name, funcs
                  imports := imports.map fun i => { path := i.path, name := i.name, spec := i.spec }
                  decls := typeNamedDecls ++ anonTypeDecls ++ typeAliasDecls ++ constDecls ++ varDecls ++
                    funcDecls ++ implDecls ++ finalDecls
                  bootstrap := cfg.bootstrap, trusted := cfg.hasTrusted
                  leanRoots := pkg.leanRoots
                  importPaths := pkg.imports.map (·.path) }
         failures }

end Perennial.Goose
