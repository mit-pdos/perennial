/-
Lean goose: the translation of a type-checked Go package (`Go.Package`,
`Perennial/Goose/GoAst.lean`) to GooseLang (`Out.Package`, `Perennial/Goose/Out.lean`).

This is a port of the Go translator (`goose/goose.go`), one Go function to one
Lean function where possible, under the same names (`expr`, `exprAddr`,
`binExpr`, `stmt`, `assignStmtWith`, `returnStmt`, `funcDecl`, ...), so that
the two can be read side by side. It produces the same GooseLang terms, which
`Perennial/Goose/Equiv/` checks by `rfl` against the `.impl` definitions the Go
translator generates. A construct it does not handle yet fails with
`unsupported: ...`; the Go translator remains the one that generates
`Perennial/Code` until the port covers it.

Every function here is total and structurally recursive (no `partial`, no
well-founded recursion), so that `translate pkg` reduces in the kernel: a
statement about what goose outputs for a given package is provable by `rfl`.

The Go translator's printer (`goose/glang/lean.go`) makes decisions of its own
(a statement `s` followed by `k` is `exceptionSeq (λ_, k) s`, an absent
continuation is no sequencing at all, a `let` of several names destructures a
tuple, ...); they are the helpers of section "Printer forms", so that the
translation functions build the printed term directly.
-/
module

public import Perennial.Goose.GoAst
public import Perennial.Goose.Out
public import Perennial.Goose.Sha256
public import Perennial.Goose.Filter

@[expose] public section

set_option autoImplicit false

namespace Perennial.Goose

open Go (Ty BasicKind Info Mode ConstVal Obj)

/-! ## The translation monad -/

/-- The decimal digits of `n` (at most `fuel` of them), before `acc`. -/
def natDigits : Nat → Nat → List Char → List Char
  | 0, _, acc => acc
  | fuel + 1, n, acc =>
    let acc := Char.ofNat (48 + n % 10) :: acc
    if n < 10 then acc else natDigits fuel (n / 10) acc

/-- `toString n`, which the kernel reduces in a module that imports this one (`Nat.repr`'s
definition is not exposed to it). -/
def natStr (n : Nat) : String := String.ofList (natDigits (n + 1) n [])


structure Ctx where
  pkg : Go.Package
  /-- The current function's results (`curFuncType.Results()`). -/
  results : List Go.Param := []
  /-- The current declaration's type parameters. -/
  typeParams : List Go.TypeParam := []
  /-- `recoverCell`: the cell `recover()` reads, `""` where it is unsupported. -/
  recoverCell : String := ""
  /-- `nextFuncLitDeferred`: the next function literal is the operand of a `defer`. -/
  funcLitDeferred : Bool := false
  /-- `spellOut`: `glangType` writes the types this translation cannot name (`typeNameable`) as
  what they denote. -/
  spellOut : Bool := false
  /-- `beforeAliases`: `glangType` writes the package's aliases as the types they denote (a type
  declared before the package's aliases may be). -/
  beforeAliases : Bool := false
  /-- `curDecl`: the declaration being translated, for messages (`F`, `T.M`, `the initializer
  of X`). -/
  curDecl : String := ""
  /-- The base name of the file of the declaration being translated. -/
  file : String := ""

/-- An unnamed struct type with fields that the translation mentions (`anonStruct`): goose
declares a structure for it. -/
structure AnonStruct where
  /-- `util.AnonStructName` -/
  name : String
  /-- how Go prints the type -/
  key : String
  /-- the struct type -/
  ty : Ty
  /-- the type parameters it mentions, with their indices (`util.AnonStructParams`) -/
  params : List (String × Nat)
  /-- its fields (`taggedStructType`, written as before the package's aliases) -/
  fields : List Out.FieldDecl
  /-- goose cannot give its fields Lean types: its values' type is opaque -/
  axiomatized : Bool

/-- What the translation accumulates: the unnamed struct types it mentions, in the order it
met them (`anonStructOrder`), each after those its fields mention. -/
structure St where
  anonStructs : List AnonStruct := []

abbrev M := ReaderT Ctx (StateT St (Except String))

def unsupported {α : Type} (what : String) : M α := throw s!"unsupported: {what}"
def nope {α : Type} (what : String) : M α := throw s!"goose bug or invalid input: {what}"

/-! ## Types (`types.go`) -/

namespace Go

def BasicKind.isInteger : BasicKind → Bool
  | .int | .int8 | .int16 | .int32 | .int64
  | .uint | .uint8 | .uint16 | .uint32 | .uint64 | .uintptr | .untypedInt | .untypedRune => true
  | _ => false

def BasicKind.isUnsigned : BasicKind → Bool
  | .uint | .uint8 | .uint16 | .uint32 | .uint64 | .uintptr => true
  | _ => false

def BasicKind.isUntyped : BasicKind → Bool
  | .untypedBool | .untypedInt | .untypedRune | .untypedFloat | .untypedComplex
  | .untypedString | .untypedNil => true
  | _ => false

def BasicKind.isNumeric : BasicKind → Bool
  | .float32 | .float64 | .complex64 | .complex128 | .untypedFloat | .untypedComplex => true
  | k => k.isInteger

def BasicKind.isBoolean : BasicKind → Bool
  | .bool | .untypedBool => true
  | _ => false

def BasicKind.isString : BasicKind → Bool
  | .string | .untypedString => true
  | _ => false

/-- The abbreviation goose writes for an untyped kind that `leanName` spells as another
type (`go.untypedBool`, an abbreviation of `go.bool`). -/
def BasicKind.aliasName : BasicKind → Option String
  | .untypedBool => "untyped bool" | .untypedString => "untyped string"
  | .untypedRune => "untyped rune"
  | _ => none

/-- The predeclared name of a basic type, as goose writes it (`go.<name>`,
`Perennial/Golang/Defn/Predeclared.lean`): each untyped kind by what `go.untyped<K>` is. -/
def BasicKind.leanName : BasicKind → Option String
  | .bool => "bool" | .int => "int" | .int8 => "int8" | .int16 => "int16"
  | .int32 => "int32" | .int64 => "int64" | .uint => "uint" | .uint8 => "uint8"
  | .uint16 => "uint16" | .uint32 => "uint32" | .uint64 => "uint64" | .uintptr => "uintptr"
  | .float32 => "float32" | .float64 => "float64" | .complex64 => "complex64"
  | .complex128 => "complex128" | .string => "string"
  -- go.untypedBool := go.bool, go.untypedString := go.string, go.untypedRune := go.untypedInt
  | .untypedBool => "bool" | .untypedInt => "untyped int" | .untypedRune => "untyped int"
  | .untypedFloat => "untyped float" | .untypedString => "string" | .untypedNil => "untyped nil"
  | .unsafePointer | .untypedComplex => none


def BasicKind.isFloat : BasicKind → Bool
  | .float32 | .float64 | .untypedFloat => true
  | _ => false

mutual
/-- `t` with type parameter `i` replaced by `args[i]`. -/
def Ty.subst (args : List Ty) : Ty → Ty
  | .typeParam n i => args.getD i (.typeParam n i)
  | .named p n as => .named p n (Ty.substList args as)
  | .pointer e => .pointer (Ty.subst args e)
  | .slice e => .slice (Ty.subst args e)
  | .array n e => .array n (Ty.subst args e)
  | .map k e => .map (Ty.subst args k) (Ty.subst args e)
  | .chan d e => .chan d (Ty.subst args e)
  | .struct fs k => .struct (Field.substList args fs) k
  | .func ps v rs => .func (Ty.substList args ps) v (Ty.substList args rs)
  | .tuple ts => .tuple (Ty.substList args ts)
  | .interface ms es xs as => .interface (Method.substList args ms) (Ty.substList args es) (Ty.substList args xs) (Ty.substList args as)
  | .union ts => .union (Term.substList args ts)
  | .alias p n as t => .alias p n (Ty.substList args as) (Ty.subst args t)
  | t@(.basic _) | t@(.unsupported _) => t
def Ty.substList (args : List Ty) : List Ty → List Ty
  | [] => []
  | t :: ts => Ty.subst args t :: Ty.substList args ts
def Field.substList (args : List Ty) : List Field → List Field
  | [] => []
  | .mk n t e g :: fs => .mk n (Ty.subst args t) e g :: Field.substList args fs
def Method.substList (args : List Ty) : List Method → List Method
  | [] => []
  | .mk n p sig :: ms => .mk n p (Ty.subst args sig) :: Method.substList args ms
def Term.substList (args : List Ty) : List Term → List Term
  | [] => []
  | .mk b t :: ts => .mk b (Ty.subst args t) :: Term.substList args ts
end

/-- `ast.Unparen` -/
def Expr.unparen : Expr → Expr
  | .paren x _ => x.unparen
  | e => e

end Go

/-- The name `go/types` prints for a basic kind. -/
def Go.BasicKind.goName : Go.BasicKind → String
  | .bool => "bool" | .int => "int" | .int8 => "int8" | .int16 => "int16" | .int32 => "int32"
  | .int64 => "int64" | .uint => "uint" | .uint8 => "uint8" | .uint16 => "uint16"
  | .uint32 => "uint32" | .uint64 => "uint64" | .uintptr => "uintptr" | .float32 => "float32"
  | .float64 => "float64" | .complex64 => "complex64" | .complex128 => "complex128"
  | .string => "string" | .unsafePointer => "unsafe.Pointer" | .untypedBool => "untyped bool"
  | .untypedInt => "untyped int" | .untypedRune => "untyped rune" | .untypedFloat => "untyped float"
  | .untypedComplex => "untyped complex" | .untypedString => "untyped string" | .untypedNil => "untyped nil"

mutual
/-- `t` as goose's messages print a type (`%v`, `types.TypeString` with package paths), for
error messages. -/
partial def Go.Ty.goString : Ty → String
  | .basic k => k.goName
  | .named p n as => (if p == "" then n else p ++ "." ++ n) ++ Go.Ty.goArgs as
  | .alias p n as _ => (if p == "" then n else p ++ "." ++ n) ++ Go.Ty.goArgs as
  | .typeParam n _ => n
  | .pointer e => "*" ++ Go.Ty.goString e
  | .slice e => "[]" ++ Go.Ty.goString e
  | .array n e => "[" ++ natStr n ++ "]" ++ Go.Ty.goString e
  | .map k e => "map[" ++ Go.Ty.goString k ++ "]" ++ Go.Ty.goString e
  | .chan d e => (match d with | .sendRecv => "chan " | .sendOnly => "chan<- " | .recvOnly => "<-chan ") ++ Go.Ty.goString e
  | .struct _ key => key
  | .func ps _ rs => "func(" ++ ", ".intercalate (Go.Ty.goList ps) ++ ")" ++
      (match rs with
       | [] => ""
       | [r] => " " ++ Go.Ty.goString r
       | _ => " (" ++ ", ".intercalate (Go.Ty.goList rs) ++ ")")
  | .interface [] [] _ _ => "interface{}"
  | .interface _ _ _ _ => "interface{...}"
  | .union _ => "union"
  | .tuple ts => "(" ++ ", ".intercalate (Go.Ty.goList ts) ++ ")"
  | .unsupported w => w
partial def Go.Ty.goList : List Ty → List String
  | [] => []
  | t :: ts => Go.Ty.goString t :: Go.Ty.goList ts
partial def Go.Ty.goArgs : List Ty → String
  | [] => ""
  | t :: ts => "[" ++ ", ".intercalate (Go.Ty.goString t :: Go.Ty.goList ts) ++ "]"
end

/-- `t.Underlying()`: a type parameter's is its constraint. -/
def underlyingIn (c : Ctx) : Ty → Except String Ty
  | .alias _ _ _ t => underlyingIn c t
  | .named p n args =>
    match c.pkg.typeDecls.find? (fun d => d.pkg == p && d.name == n) with
    | some d => .ok (d.underlying.subst args).unaliasTop
    | none => .error s!"goose bug or invalid input: no declaration of the type {p}.{n}"
  | .typeParam n i => match c.typeParams[i]? with
    | some tp => .ok tp.constraint.unaliasTop
    | none => .error s!"goose bug or invalid input: type parameter {n} out of range"
  | t => .ok t

def underlying (t : Ty) : M Ty := fun c => StateT.lift (underlyingIn c t)

/-- `underlyingType`: the underlying type, through a type parameter whose constraint is a
single term (`T ~[]int`). -/
def underlyingTypeIn (c : Ctx) (t : Ty) : Except String Ty := do
  match ← underlyingIn c t with
  | .interface _ [.union [.mk _ u]] _ _ => underlyingIn c u
  | u => pure u

def underlyingType (t : Ty) : M Ty := fun c => StateT.lift (underlyingTypeIn c t)

/-- `types.Identical` -/
def identical (a b : Ty) : Bool := a == b

def isTypeParam (t : Ty) : Bool :=
  match t.unaliasTop with
  | .typeParam _ _ => true
  | _ => false

/-- `typeJoin`, given whether `t1` is assignable to `t2` and `t2` to `t1`. -/
def typeJoin (t1 t2 : Ty) (a12 a21 : Bool) : M Ty :=
  if a12 then pure t2 else if a21 then pure t1
  else unsupported "comparison between non-assignable types"

/-- `fieldName` -/
def fieldName (i : Nat) (s : String) : String := if s == "_" then "_#" ++ natStr i else s

/-- `types.Id` -/
def methodId (name pkg : String) : String := if pkg == "" then name else pkg ++ "." ++ name

/-- The packages the translation imports (`ctx.importNames`): those its goose config keeps. -/
def importedPaths (c : Ctx) : List String :=
  (c.pkg.imports.filter fun i => c.pkg.config.shouldImport (if i.spec == "" then i.path else i.spec)).map (·.path)

/-- A named type or alias of package `p` (`""`: predeclared) can be named: the package is
this one or an import. -/
def pkgNameable (c : Ctx) (p : String) : Bool :=
  p == "" || p == c.pkg.path || (importedPaths c).contains p

mutual
/-- `typeNameable`: every named type and alias `t` mentions is predeclared, of this package or
of an imported package. -/
def typeNameable (c : Ctx) : Ty → Bool
  | .basic _ | .typeParam _ _ => true
  | .named p _ as => pkgNameable c p && typeNameableList c as
  | .alias p _ as _ => pkgNameable c p && typeNameableList c as
  | .pointer e | .slice e | .array _ e | .chan _ e => typeNameable c e
  | .map k e => typeNameable c k && typeNameable c e
  | .func ps _ rs => typeNameableList c ps && typeNameableList c rs
  | .struct fs _ => typeNameableFields c fs
  | .interface ms _ _ as => typeNameableMethods c ms && typeNameableList c as
  | .union ts => typeNameableTerms c ts
  | .tuple _ | .unsupported _ => false
termination_by structural t => t
def typeNameableList (c : Ctx) : List Ty → Bool
  | [] => true
  | t :: ts => typeNameable c t && typeNameableList c ts
termination_by structural t => t
def typeNameableFields (c : Ctx) : List Go.Field → Bool
  | [] => true
  | .mk _ t _ _ :: fs => typeNameable c t && typeNameableFields c fs
termination_by structural t => t
def typeNameableMethods (c : Ctx) : List Go.Method → Bool
  | [] => true
  | .mk _ _ t :: ms => typeNameable c t && typeNameableMethods c ms
termination_by structural t => t
def typeNameableTerms (c : Ctx) : List Go.Term → Bool
  | [] => true
  | .mk _ t :: ts => typeNameable c t && typeNameableTerms c ts
termination_by structural t => t
end

mutual
/-- `typeTranslatability.check`: goose can give the values of `t` a Lean type (`byValue`: the
value itself, not through a reference). -/
def valueTranslatable (c : Ctx) (byValue : Bool) : Ty → Bool
  | .basic k => !byValue || match k with
    | .complex64 | .complex128 | .untypedBool | .untypedInt | .untypedRune | .untypedFloat
    | .untypedComplex | .untypedNil => false
    | _ => true
  | .alias p n as t => (if p == "" then (n == "any" || n == "byte" || n == "rune") else pkgNameable c p) &&
      valueTranslatableList c byValue as && (!byValue || valueTranslatable c true t)
  | .named p n as => (if p == "" then (n == "error" || n == "comparable") else pkgNameable c p) &&
      valueTranslatableList c byValue as
  | .typeParam _ _ => true
  | .pointer e | .slice e | .chan _ e => valueTranslatable c false e
  | .array _ e => valueTranslatable c byValue e
  | .map k e => valueTranslatable c false k && valueTranslatable c false e
  | .func ps _ rs => valueTranslatableList c false ps && valueTranslatableList c false rs
  | .interface _ _ xs as => valueTranslatableList c false xs && valueTranslatableList c false as
  | .union ts => valueTranslatableTerms c ts
  | .struct fs _ => valueTranslatableFields c fs
  | .tuple _ | .unsupported _ => false
termination_by structural t => t
def valueTranslatableList (c : Ctx) (byValue : Bool) : List Ty → Bool
  | [] => true
  | t :: ts => valueTranslatable c byValue t && valueTranslatableList c byValue ts
termination_by structural t => t
def valueTranslatableFields (c : Ctx) : List Go.Field → Bool
  | [] => true
  | .mk _ t _ _ :: fs => valueTranslatable c true t && valueTranslatableFields c fs
termination_by structural t => t
def valueTranslatableTerms (c : Ctx) : List Go.Term → Bool
  | [] => true
  | .mk _ t :: ts => valueTranslatable c false t && valueTranslatableTerms c ts
termination_by structural t => t
end

/-- `util.AnonStructName`: `struct#` and the first 4 bytes of the hash of the struct type's
Go spelling. -/
def anonStructName (key : String) : String := "struct#" ++ Sha256.hexPrefix key 4

mutual
/-- The type parameters `t` mentions, by index, each once (`util.AnonStructParams`'s walk), after
those in `acc`. -/
def tparamsOf (acc : List (String × Nat)) : Ty → List (String × Nat)
  | .typeParam n i => if acc.any (·.2 == i) then acc else acc ++ [(n, i)]
  | .alias _ _ as t => tparamsOf (tparamsOfList acc as) t
  | .named _ _ as => tparamsOfList acc as
  | .pointer e | .slice e | .array _ e | .chan _ e => tparamsOf acc e
  | .map k e => tparamsOf (tparamsOf acc k) e
  | .func ps _ rs => tparamsOfList (tparamsOfList acc ps) rs
  | .struct fs _ => tparamsOfFields acc fs
  | .interface _ _ xs as => tparamsOfList (tparamsOfList acc xs) as
  | .union ts => tparamsOfTerms acc ts
  | .tuple ts => tparamsOfList acc ts
  | .basic _ | .unsupported _ => acc
termination_by structural t => t
def tparamsOfList (acc : List (String × Nat)) : List Ty → List (String × Nat)
  | [] => acc
  | t :: ts => tparamsOfList (tparamsOf acc t) ts
termination_by structural t => t
def tparamsOfFields (acc : List (String × Nat)) : List Go.Field → List (String × Nat)
  | [] => acc
  | .mk _ t _ _ :: fs => tparamsOfFields (tparamsOf acc t) fs
termination_by structural t => t
def tparamsOfTerms (acc : List (String × Nat)) : List Go.Term → List (String × Nat)
  | [] => acc
  | .mk _ t :: ts => tparamsOfTerms (tparamsOf acc t) ts
termination_by structural t => t
end

/-- `util.AnonStructParams` -/
def anonStructParams (t : Ty) : List (String × Nat) := tparamsOf [] t

mutual
/-- `ctx.glangType` -/
def glangType : Ty → M Out.GoType
  | .basic k => match k.leanName, k.aliasName with
    | some n, some a => pure (.alias a (.basic n))
    | some n, none => pure (.basic n)
    | none, _ => if k == .unsafePointer then pure (.alias "unsafe.Pointer" (.named "unsafe.Pointer" []))
      else unsupported "an untyped complex type"
  | .named "" "error" [] =>
    pure (.alias "error" (.interface [.method "Error" (.mk [] false [.basic "string"])]))
  | .named "" "comparable" [] => pure (.alias "comparable" (.named "comparable" []))
  -- `byte`, `rune` (named basic types), `any`
  | .alias "" n [] t => do pure (.alias n (← glangType t))
  -- an alias by name: its descriptor `A.ty`, which is the type it denotes; or the type it
  -- denotes, with `spellOut` if it cannot be named, or with `beforeAliases` if it is the package's
  | .alias p n args t => do
    let c ← read
    if (c.spellOut && !typeNameable c (.alias p n args t)) || (c.beforeAliases && p == c.pkg.path) then
      glangType t
    else pure (.aliasNamed (p ++ "." ++ n) (← glangTypes args) (← glangType t))
  | .named "" n _ => unsupported s!"the predeclared type {n}"
  | .named p n args => do
    let c ← read
    -- with `spellOut`, a type of a package the translation does not import is written as its
    -- descriptor's definition
    if c.spellOut && p != c.pkg.path && !(importedPaths c).contains p then
      pure (.namedLit (p ++ "." ++ n) (← glangTypes args))
    else pure (.named (p ++ "." ++ n) (← glangTypes args))
  | .typeParam _ i => pure (.tparam i)
  | .pointer e => do pure (.pointer (← glangType e))
  | .slice e => do pure (.slice (← glangType e))
  | .array n e => do pure (.array n (← glangType e))
  | .map k e => do pure (.map (← glangType k) (← glangType e))
  | .chan d e => do
    let d : Out.ChanDir := match d with
      | .sendRecv => .sendrecv | .sendOnly => .sendonly | .recvOnly => .recvonly
    pure (.chan d (← glangType e))
  | .func ps v rs => do pure (.func (.mk (← glangTypes ps) v (← glangTypes rs)))
  | .struct [] _ => pure (.struct [])
  -- an unnamed struct type with fields: its structure's `X.underlying` (`anonStructOf`), which
  -- is registered, after those its fields mention, the first time it is met
  | .struct fs key => do
    let name := anonStructName key
    let params := anonStructParams (.struct fs key)
    -- by its Go spelling, so that the kernel need not compute hashes to translate a function
    -- (two spellings of one name are refused for the whole file, `translateFile`)
    match (← get).anonStructs.find? (·.key == key) with
    | some _ => pure ()
    | none =>
      let fields ← withReader (fun c => { c with beforeAliases := true }) (glangFields 0 fs)
      let c ← read
      let ax := !valueTranslatableFields c fs
      modify fun st => { st with anonStructs := st.anonStructs ++
        [{ name, key, ty := .struct fs key, params, fields, axiomatized := ax }] }
    pure (.anonStruct name (params.map fun (_, i) => .tparam i) (.struct (← glangFields 0 fs)))
  | .interface ms es _ _ => do pure (.interface ((← glangMethods ms) ++ (← glangEmbeddeds es)))
  | .union _ => nope "a union as a type"
  | .tuple _ => nope "a tuple type as a value's type"
  | .unsupported w => unsupported w
termination_by structural x => x
def glangTypes : List Ty → M (List Out.GoType)
  | [] => pure []
  | t :: ts => do pure ((← glangType t) :: (← glangTypes ts))
termination_by structural x => x
/-- `taggedStructType` -/
def glangFields (i : Nat) : List Go.Field → M (List Out.FieldDecl)
  | [] => pure []
  | .mk n t e g :: fs => do
    let t ← glangType t
    let f : Out.FieldDecl := if e then .embedded (fieldName i n) t g else .field (fieldName i n) t g
    pure (f :: (← glangFields (i + 1) fs))
termination_by structural x => x
def glangMethods : List Go.Method → M (List Out.InterfaceElem)
  | [] => pure []
  | .mk n p (.func ps v rs) :: ms => do
    -- `nameableSignature`
    let c ← read
    let spell := c.spellOut || typeNameable c (.func ps v rs)
    let sig ← withReader (fun c => { c with spellOut := !spell || c.spellOut }) do
      pure (Out.Signature.mk (← glangTypes ps) v (← glangTypes rs))
    pure (.method (methodId n p) sig :: (← glangMethods ms))
  | _ :: _ => nope "a method without a signature"
termination_by structural x => x
def glangEmbeddeds : List Ty → M (List Out.InterfaceElem)
  | [] => pure []
  | .union ts :: es => do pure (.typeElem (← glangTerms ts) :: (← glangEmbeddeds es))
  | t :: es => do pure (.typeElem [.term (← glangType t)] :: (← glangEmbeddeds es))
termination_by structural x => x
def glangTerms : List Go.Term → M (List Out.TypeTerm)
  | [] => pure []
  | .mk tilde t :: ts => do
    let t ← glangType t
    pure ((if tilde then .underlying t else .term t) :: (← glangTerms ts))
termination_by structural x => x
end

/-! ## Printer forms (`glang/lean.go`) -/

namespace Out

def binder (name : String) : Binder :=
  if name == "_" || name == "" then .anon else .named name

/-- `App (App (Val exceptionSeq) (Lam BAnon k)) e`: run `e`, then `k` unless `e` returned,
broke or continued (`eExnSeq`). -/
def exnSeq (e k : Expr) : Expr := .app (.app (.prim .exceptionSeq) (.lam .anon k)) e

/-- `SeqExpr{e, cont}` -/
def seqE (e : Expr) : Option Expr → Expr
  | none => e
  | some k => exnSeq e k

/-- `DoExpr{e}` -/
def doE (e : Expr) : Expr := .app (.prim .doExecute) e

/-- `NewDoSeq(e, cont)` -/
def doSeq (e : Expr) (cont : Option Expr) : Expr := seqE (doE e) cont

/-- `ReturnExpr{v}` -/
def retE (v : Expr) : Expr := .app (.prim .doReturn) v

/-- `TupleExpr` in expression position (`ePair`): `#()` if empty, else left-nested pairs. -/
def tuple : List Expr → Expr
  | [] => .unit
  | e :: es => es.foldl .pair e

/-- `LetExpr{names, v, cont}`. Several names destructure the tuple `v` (`ePair`) through
`__p`. -/
def letE (names : List String) (v : Expr) : Option Expr → Except String Expr
  | none => if names.isEmpty then pure v else throw "goose bug: let with no continuation"
  | some k => pure <| match names with
    | [] => .seq v k
    | [n] => .let_ (binder n) v k
    | _ =>
      let n := names.length
      let p : Expr := .var "__p"
      let proj (i : Nat) : Expr :=
        let e := (n - 1 - i).repeat Expr.fst p
        if i > 0 then .snd e else e
      let body := (List.range n).reverse.foldl
        (fun body i => .let_ (binder (names.getD i "")) (proj i) body) k
      .let_ (binder "__p") v body

def let1 (name : String) (v k : Expr) : Expr := .let_ (binder name) v k

def instrApp (i : Instr) (e : Expr) : Expr := .app (.instr i) e

/-- `DerefExpr{x, t}` -/
def load (t : GoType) (x : Expr) : Expr := instrApp (.load t) x

/-- `StoreStmt{dst, t, x}` -/
def store (t : GoType) (dst x : Expr) : Expr := instrApp (.store t) (.pair dst x)

/-- `GoAlloc t (GoZeroVal t #())`: a new variable of type `t` with its zero value -/
def allocZero (t : GoType) : Expr := instrApp (.alloc t) (instrApp (.zeroVal t) .unit)

def convert (a b : GoType) (e : Expr) : Expr := instrApp (.convert a b) e

def notE (e : Expr) : Expr := instrApp (.goUnOp .not (.basic "bool")) e

/-- `ForLoopExpr{cond, post, body}` -/
def forLoop (cond body post : Expr) : Expr :=
  .app (.app (.app (.prim .doFor) (.lam .anon cond)) (.lam .anon body)) (.lam .anon post)

/-- `eLam`: `Lam x₁ (Lam x₂ ... body)`, `Lam BAnon body` if there are no names. -/
def lam (names : List String) (body : Expr) : Expr :=
  match names with
  | [] => .lam .anon body
  | _ => names.foldr (fun x e => .lam (binder x) e) body

/-- `λ: x₁ x₂ ..., body` as a value (`vLam`): `LamV x₁ (Lam x₂ ...)`, `LamV BAnon` if none. -/
def vLam (names : List String) (body : Expr) : Val :=
  match names with
  | [] => .lamV .anon body
  | x :: xs => .lamV (binder x) (xs.foldr (fun x e => .lam (binder x) e) body)

/-- `eApp f args`: left-nested `App`s. -/
def apps (f : Expr) (args : List Expr) : Expr := args.foldl .app f

/-- `NewCallExpr(f, args...)` printed as an expression: `f` applied to the arguments, to `#()`
if there are none. -/
def call (f : Expr) (args : List Expr) : Expr := apps f (if args.isEmpty then [.unit] else args)

/-- A `FuncResolve` applied to `#()`. -/
def funcResolve (f : String) (targs : List GoType) : Expr := .app (.instr (.funcResolve f targs)) .unit

/-- `BinaryExpr` of `||`: `If x #true y` -/
def lor (x y : Expr) : Expr := .ite x (.lit (.bool true)) y

def goOp (o : Op) (t : GoType) (x y : Expr) : Expr := instrApp (.goOp o t) (.pair x y)

/-- `CatchBreakExpr` -/
def catchBreak (e : Expr) : Expr := .app (.prim .catchBreak) e

/-- `CatchLabelExpr` -/
def catchLabel (l : String) (e : Expr) : Expr := .app (.app (.prim .catchLabel) (.lit (.name l))) e

/-- `letE` of one name or of none, which needs no destructuring. -/
def letName (name : String) (v k : Expr) : Expr := if name == "" then .seq v k else let1 name v k

end Out

open Out (exnSeq seqE doE doSeq retE letE let1 instrApp load store allocZero)

def liftE {α : Type} (x : Except String α) : M α := fun _ => StateT.lift x

/-! ## Expressions -/

/-- `handleImplicitConversion`: `e` of type `from` used at type `to` (`none` for `_`). -/
def implicitConversion (from_ : Ty) (to : Option Ty) (e : Out.Expr) : M Out.Expr := do
  let some to := to | return e
  if identical from_ to then return e
  if !isTypeParam from_ && identical (← underlying from_) (← underlying to) then return e
  pure (Out.convert (← glangType from_) (← glangType to) e)

/-- `constantLiteral`: the constant `v` of type `t`; `bits`: its value at `float64` and at
`float32`. -/
def constantLiteral (t : Ty) (v : ConstVal) (bits : Option (Nat × Nat)) : M Out.Expr := do
  match ← underlying t with
  | .basic k =>
    -- an integer-valued untyped float constant used at an integer type
    let v := if k.isInteger then (match v with | .float n 1 => ConstVal.int n | v => v) else v
    let int (mk : Int → Out.Lit) : M Out.Expr := match v with
      | .int z => pure (.lit (mk z))
      | _ => nope "expected integer constant"
    match k with
    | .bool | .untypedBool => match v with
      | .bool b => pure (.lit (.bool b))
      | _ => nope "expected a boolean constant"
    | .uint64 | .int64 | .int | .uint | .uintptr => int .w64
    | .uint32 | .int32 => int .w32
    | .uint16 | .int16 => int .w16
    | .uint8 | .int8 => int .w8
    | .string | .untypedString => match v with
      | .string bs => pure (.lit (.str bs))
      | _ => nope "expected a string constant"
    | .untypedNil => pure (.val .untypedNil)
    | .untypedInt | .untypedRune => match v with
      | .int z => pure (.lit (.int z))
      | _ => unsupported "unsupported constant val"
    | .untypedFloat => match v with
      | .int z => pure (.lit (.rat z 1))
      | .float n d => pure (.lit (.rat n d))
      | _ => unsupported "unsupported constant val"
    | .float64 => match bits with
      | some (b, _) => pure (.lit (.w64 b))
      | none => nope "a float64 constant without its bits"
    | .float32 => match bits with
      | some (_, b) => pure (.lit (.w32 b))
      | none => nope "a float32 constant without its bits"
    | _ => unsupported "unsupported constant val"
  | _ => unsupported "unsupported constant val"

/-- The value of a constant expression of info `i`, if `exprSpecial` translates it as a
constant before looking at its syntax (a floating-point constant). -/
def floatConstant? (i : Info) : M (Option Out.Expr) := do
  match i.val with
  | some v => match ← underlying i.ty with
    | .basic .float32 | .basic .float64 => some <$> constantLiteral i.ty v i.bits
    | _ => pure none
  | none => pure none

/-- Go's `%q` of a string, for messages. -/
def goQuote (s : String) : String :=
  "\"" ++ String.join (s.toList.map fun c =>
    if c == '"' then "\\\"" else if c == '\\' then "\\\\" else if c == '\n' then "\\n"
    else if c == '\t' then "\\t" else c.toString) ++ "\""

/-- `checkNotSkipped`: translated code may not use a skipped package variable (of this package
or of one it imports), referenced at `pos`. -/
def checkNotSkipped (pkg name pos : String) : M Unit := do
  let c ← read
  let reason := if pkg == c.pkg.path then c.pkg.config.skipReason name
    else (c.pkg.depSkips.lookup pkg).bind (·.lookup name)
  if let some r := reason then
    let shown := if pkg == c.pkg.path then name else pkg ++ "." ++ name
    let decl := if c.curDecl == "" then "code" else c.curDecl
    unsupported s!"skipped variable {shown} (skip: {goQuote r}) is referenced by translated {decl} at {pos}; translate {name} or do not translate {decl}"

/-- `perIterationLoopVar`: a loop variable that escapes, in a file whose language version
shares it among the iterations, is refused (goose gives each iteration its own). -/
def perIterationLoopVar (x : String) : M Unit := do
  let c ← read
  if let some v := c.pkg.sharedLoopVars.lookup c.file then
      unsupported s!"loop variable {x} is captured or its address taken, and this file's language version {v} (before go1.22) shares it among the iterations"

/-- `exprAddr` of an identifier. -/
def identAddr (name : String) (i : Info) : Obj → M Out.Expr
  | .localVar _ _ => pure (.var name)
  | .pkgVar pkg => do
    checkNotSkipped pkg name i.pos
    pure (.app (.instr (.globalVarAddr (pkg ++ "." ++ name))) .unit)
  | _ => unsupported "exprAddr of ident that is not a var"

/-- `functionNamed` -/
def function (name : String) (pkg : String) (targs : List Ty) : M Out.Expr := do
  let ctx ← read
  if pkg != ctx.pkg.path then nope "expected function ident to refer to local function"
  pure (Out.funcResolve (pkg ++ "." ++ name) (← glangTypes targs))

/-- `builtinIdent`: the predeclared identifier `n`, of info `i` at this use. -/
def builtinIdent (n : String) (i : Info) : M Out.Expr := do
  let resolve (targs : List Out.GoType) : Out.Expr := Out.funcResolve n targs
  match n with
  | "append" | "len" | "cap" | "copy" | "delete" | "close" | "clear" =>
    match i.ty with
    | .func (p :: _) _ _ => pure (resolve [← glangType p])
    | _ => nope s!"builtin {n} without parameters"
  | "panic" => pure (resolve [])
  | "min" | "max" =>
    match i.ty with
    | .func ps@(p :: _) _ _ => do
      let ty ← glangType p
      pure (resolve (ps.map fun _ => ty))
    | _ => nope "min/max with no params"
  | "new" | "recover" => nope s!"{n} should be handled elsewhere"
  | _ => unsupported s!"builtin identifier {n}"

/-- `identExpr` of an identifier that is not a variable. -/
def identExpr (name : String) (obj : Obj) (i : Info) (mb : Bool) : M Out.Expr := do
  match obj with
  | .const "" _ v => match name with  -- true, false, iota (`builtinIdent`)
    | "true" | "false" => match v with
      | .bool b => pure (.lit (.bool b))
      | _ => nope "true or false that is not a boolean"
    | _ => constantLiteral i.ty v i.bits
  | .nil => pure (.val .untypedNil)
  | .builtin n => builtinIdent n i
  | .const _ t v => do
    -- the constant by name (`termIdent`), which denotes `constantLiteral` of its value at its
    -- type, converted to the type of this use
    let bits := if identical t i.ty then i.bits else none
    match ← constantLiteral t v bits with
    | .val c => implicitConversion t (some i.ty) (.val (.constRef name c))
    | _ => nope "a constant that is not a value"
  | .func pkg targs => function name pkg targs
  | .localVar _ _ | .pkgVar _ => nope "variable references should get translated via exprAddr"
  | _ => unsupported "unrecognized kind of identifier; not local variable or global function"

def binOp : Go.BinOp → Option (Out.Op × Bool)
  | .add => some (.plus, false) | .sub => some (.sub, false) | .mul => some (.mul, false)
  | .quo => some (.div, false) | .rem => some (.remainder, false) | .and => some (.and, false)
  | .or => some (.or, false) | .xor => some (.xor, false) | .shl => some (.shiftl, false)
  | .shr => some (.shiftr, false) | .andNot => some (.bitClear, false) | .eql => some (.equals, false)
  | .neq => some (.equals, true) | .lss => some (.lt, false) | .gtr => some (.gt, false)
  | .leq => some (.le, false) | .geq => some (.ge, false)
  | .land | .lor => none

def isShift : Go.BinOp → Bool
  | .shl | .shr => true
  | _ => false

/-- `shiftCount`: the count `y` (translated `ey`) of type `yT` of a shift, as a `uint64`. -/
def shiftCount (yT : Ty) (ey : Out.Expr) : M Out.Expr := do
  match ← underlying yT with
  | .basic k =>
    if k.isInteger && !k.isUnsigned && !k.isUntyped then
      pure (.app (.prim (.shiftCount (← glangType yT))) ey)
    else implicitConversion yT (some (.basic .uint64)) ey
  | _ => unsupported s!"shift count of type {yT.goString} (not a basic integer type)"

/-- `binExpr`, given the translations of the operands `ex` and `ey` of types `xT` and `yT`
(`xy`, `yx`: whether either is assignable to the other); `i` is the binary expression's
info. -/
def binExprCore (op : Go.BinOp) (xT yT : Ty) (xy yx : Bool) (ex ey : M Out.Expr) (i : Info) :
    M Out.Expr := do
  let compType ← if isShift op then pure xT else typeJoin xT yT xy yx
  match compType with
  | .basic .untypedInt | .basic .untypedRune | .basic .untypedString =>
    match i.val with
    | some v => return ← constantLiteral i.ty v i.bits
    | none => nope "untyped binary expression with no constant value"
  | _ => pure ()
  -- the right operand is translated first, as `binExpr` does
  let y ← if isShift op then shiftCount yT (← ey) else implicitConversion yT (some compType) (← ey)
  let x ← implicitConversion xT (some compType) (← ex)
  match op with
  | .land => pure (.ite x y (.lit (.bool false)))
  | .lor => pure (.ite x (.lit (.bool true)) y)
  | op => match binOp op with
    | some (o, neg) =>
      let e := Out.goOp o (← glangType compType) x y
      pure (if neg then Out.notE e else e)
    | none => nope "binary operator"

/-- The signature of a callee of type `t`. -/
def signature (t : Ty) : M (List Ty × Bool × List Ty) := do
  match ← underlying t with
  | .func ps v rs => pure (ps, v, rs)
  | _ => nope "function should have signature type"

/-- `sliceLiteralAux`: the slice of element type `elemT` of the values `es`. -/
def sliceLiteral (es : List (Out.Expr × Ty)) (elemT : Ty) : M Out.Expr := do
  if es.isEmpty then return .lit .sliceNil
  let et ← glangType elemT
  let names := (List.range es.length).map fun i => "$sl" ++ natStr i
  let elts := names.map fun n => Out.KeyedElement.mk none (.expression et (.var n))
  let mut e : Out.Expr := .app (.instr (.compositeLiteral (.slice et))) (.litValue elts)
  for i in (List.range es.length).reverse do
    let (a, t) := es.getD i (default, default)
    e := let1 ("$sl" ++ natStr i) (← implicitConversion t (some elemT) a) e
  pure e

/-- `callExprPrelude`: bind the arguments `args` (translated, with their types) of a call of
a function of type `fnTy`, converted to the parameters' types, to `$a0`, `$a1`, ..., around
`cont`. A single argument of a tuple type (a call with several results) is destructured into
`$ret0`, `$ret1`, .... A variadic function's extra arguments are a slice literal. With
`firstParamTy` (`append(s, t...)` and `copy`, whose second argument may be a string), each
argument is converted to the first parameter's type. -/
def callPrelude (fnTy : Ty) (args : List (Out.Expr × Ty)) (ellipsis : Bool)
    (firstParamTy : Bool) (cont : Out.Expr) : M Out.Expr := do
  let (params, variadic, _) ← signature fnTy
  let (inters, destr) : List (Out.Expr × Ty) × Option (Out.Expr × Nat) := match args with
    | [(a, .tuple ts)] =>
      ((List.range ts.length).map (fun i => (Out.Expr.var ("$ret" ++ natStr i), ts.getD i default)),
        some (a, ts.length))
    | _ => (args, none)
  let mut e := cont
  let mut i := params.length
  if variadic && !ellipsis then
    let elemT ← match params.getLast? with
      | some (.slice t) => pure t
      | _ => nope "a variadic parameter that is not a slice"
    e := let1 ("$a" ++ natStr (i - 1)) (← sliceLiteral (inters.drop (i - 1)) elemT) e
    i := i - 1
  for j in (List.range i).reverse do
    let (a, t) := inters.getD j (default, default)
    let paramTy := params.getD (if firstParamTy then 0 else j) default
    e := let1 ("$a" ++ natStr j) (← implicitConversion t (some paramTy) a) e
  if let some (v, k) := destr then
    e ← liftE (letE ((List.range k).map (fun i => "$ret" ++ natStr i)) v (some e))
  pure e

/-- `callArgs`: the names `callPrelude` binds the arguments to, one per parameter. -/
def callArgs (fnTy : Ty) : M (List Out.Expr) := do
  let (params, _, _) ← signature fnTy
  pure ((List.range params.length).map fun i => .var ("$a" ++ natStr i))

/-- The literal 1 at a type of basic kind `k`, for `x++` (`incDecStmt`). -/
def one : BasicKind → Option Out.Lit
  | .uint64 | .int64 | .int | .uint => some (.w64 1)
  | .uint32 | .int32 => some (.w32 1)
  | .uint16 | .int16 => some (.w16 1)
  | .uint8 | .int8 => some (.w8 1)
  -- the bits of 1.0
  | .float64 => some (.w64 4607182418800017408)
  | .float32 => some (.w32 1065353216)
  | _ => none

/-! ### Struct fields (`fieldSelection`, `fieldAddrSelection`) -/

/-- `getStructInfo`: for a (pointer to a) struct type `t`, whether it is through a pointer,
the struct type's fields, and its type (the defined type, or the unnamed struct type). -/
def structInfo (t : Ty) : M (Bool × List Go.Field × Ty) := do
  let (ptr, t) := match t.unaliasTop with
    | .pointer e => (true, e.unaliasTop)
    | t => (false, t)
  match t with
  | .named _ _ _ => match ← underlying t with
    | .struct fs _ => pure (ptr, fs, t)
    | _ => nope s!"expected (pointer to) struct type for base of selector"
  | .struct fs@(_ :: _) _ => pure (ptr, fs, t)
  | _ => nope s!"expected (pointer to) struct type for base of selector"

/-- `structInfoToGlangType` -/
def structGlangType (t : Ty) : M Out.GoType := glangType t

/-- `fieldSelection`: from `expr : curType`, get fields (`StructFieldGet`) along `index` up to
the first one through a pointer; the rest of the index, the type and the expression. -/
def fieldSelection : List Nat → Ty → Out.Expr → M (List Nat × Ty × Out.Expr)
  | [], t, e => pure ([], t, e)
  | i :: is, t, e => do
    let (ptr, fs, st) ← structInfo t
    if ptr then return (i :: is, (match t.unaliasTop with | .pointer x => x | x => x), e)
    let some (.mk n ft _ _) := fs[i]? | nope "field index out of range"
    fieldSelection is ft (instrApp (.structFieldGet (← structGlangType st) n) e)

/-- `fieldAddrSelection`: from `expr : ptr<curType>`, the address of the field at `index`. -/
def fieldAddrSelection : List Nat → Ty → Out.Expr → M (Ty × Out.Expr)
  | [], t, e => pure (t, e)
  | i :: is, t, e => do
    let (ptr, fs, st) ← structInfo t
    let e ← if ptr then do pure (load (← glangType t) e) else pure e
    let some (.mk n ft _ _) := fs[i]? | nope "field index out of range"
    fieldAddrSelection is ft (instrApp (.structFieldRef (← glangType st) n) e)

/-! ### Syntactic analyses (`ast.Inspect`) -/

/-- What a visitor says of a node: it is what is looked for, look no further below it, or
look at its children. -/
inductive Visit where
  | found | skip | descend

mutual
/-- `ast.Inspect` of an expression: whether `fe`/`fs` find a node. -/
def Go.Expr.any (fe : Go.Expr → Visit) (fs : Go.Stmt → Visit) (e : Go.Expr) : Bool :=
  match fe e with
  | .found => true
  | .skip => false
  | .descend => match e with
    | .ident _ _ _ | .basicLit _ | .typeExpr _ | .unsupported _ _ => false
    | .paren x _ | .unary _ x _ | .star x _ | .selector x _ _ _ | .fieldSel x _ _ _
    | .indexList x _ | .typeAssert x _ _ => Go.Expr.any fe fs x
    | .binary _ x y _ _ _ | .index x y _ => Go.Expr.any fe fs x || Go.Expr.any fe fs y
    | .call f args _ _ => Go.Expr.any fe fs f || Go.Expr.anyList fe fs args
    | .compositeLit _ elts _ => Go.Elt.anyList fe fs elts
    | .slice x l h m _ =>
      Go.Expr.any fe fs x || Go.Expr.anyOpt fe fs l || Go.Expr.anyOpt fe fs h || Go.Expr.anyOpt fe fs m
    | .funcLit _ _ body _ => Go.Stmt.anyList fe fs body
termination_by structural e
def Go.Expr.anyList (fe : Go.Expr → Visit) (fs : Go.Stmt → Visit) : List Go.Expr → Bool
  | [] => false
  | e :: es => Go.Expr.any fe fs e || Go.Expr.anyList fe fs es
termination_by structural x => x
def Go.Expr.anyOpt (fe : Go.Expr → Visit) (fs : Go.Stmt → Visit) : Option Go.Expr → Bool
  | none => false
  | some e => Go.Expr.any fe fs e
termination_by structural x => x
def Go.Elt.anyList (fe : Go.Expr → Visit) (fs : Go.Stmt → Visit) : List Go.Elt → Bool
  | [] => false
  | .kv k v :: es => Go.Expr.any fe fs k || Go.Expr.any fe fs v || Go.Elt.anyList fe fs es
  | .val v :: es => Go.Expr.any fe fs v || Go.Elt.anyList fe fs es
termination_by structural x => x
def Go.Stmt.any (fe : Go.Expr → Visit) (fs : Go.Stmt → Visit) (s : Go.Stmt) : Bool :=
  match fs s with
  | .found => true
  | .skip => false
  | .descend => match s with
    | .expr x | .incDec x _ | .go x | .dfr x => Go.Expr.any fe fs x
    | .assign l r | .define l r | .varSpec l r => Go.Expr.anyList fe fs l || Go.Expr.anyList fe fs r
    | .constDecl l => Go.Expr.anyList fe fs l
    | .assignOp _ l r _ _ | .send l r => Go.Expr.any fe fs l || Go.Expr.any fe fs r
    | .ret rs => Go.Expr.anyList fe fs rs
    | .ifS i c t e => Go.Stmt.anyOpt fe fs i || Go.Expr.any fe fs c || Go.Stmt.anyList fe fs t ||
      Go.Stmt.anyOpt fe fs e
    | .forS i c p b => Go.Stmt.anyOpt fe fs i || Go.Expr.anyOpt fe fs c || Go.Stmt.anyOpt fe fs p ||
      Go.Stmt.anyList fe fs b
    | .range k v _ x b => Go.Expr.anyOpt fe fs k || Go.Expr.anyOpt fe fs v || Go.Expr.any fe fs x ||
      Go.Stmt.anyList fe fs b
    | .block ss | .varDecl ss => Go.Stmt.anyList fe fs ss
    | .labeled _ s => Go.Stmt.any fe fs s
    | .switch i t cs => Go.Stmt.anyOpt fe fs i || Go.Expr.anyOpt fe fs t || Go.CaseClause.anyList fe fs cs
    | .typeSwitch i _ y cs => Go.Stmt.anyOpt fe fs i || Go.Expr.any fe fs y || Go.CaseClause.anyList fe fs cs
    | .select cs => Go.CommClause.anyList fe fs cs
    | .typeDecl | .brk | .cont | .brkTo _ | .contTo _ | .fallthrough | .unsupported _ => false
termination_by structural s
def Go.Stmt.anyList (fe : Go.Expr → Visit) (fs : Go.Stmt → Visit) : List Go.Stmt → Bool
  | [] => false
  | s :: ss => Go.Stmt.any fe fs s || Go.Stmt.anyList fe fs ss
termination_by structural x => x
def Go.Stmt.anyOpt (fe : Go.Expr → Visit) (fs : Go.Stmt → Visit) : Option Go.Stmt → Bool
  | none => false
  | some s => Go.Stmt.any fe fs s
termination_by structural x => x
def Go.CaseClause.anyList (fe : Go.Expr → Visit) (fs : Go.Stmt → Visit) : List Go.CaseClause → Bool
  | [] => false
  | .mk l _ b :: cs => (match l with
      | some es => Go.Expr.anyList fe fs es
      | none => false) || Go.Stmt.anyList fe fs b || Go.CaseClause.anyList fe fs cs
termination_by structural x => x
def Go.CommClause.anyList (fe : Go.Expr → Visit) (fs : Go.Stmt → Visit) : List Go.CommClause → Bool
  | [] => false
  | .dflt b :: cs => Go.Stmt.anyList fe fs b || Go.CommClause.anyList fe fs cs
  | .send c v b :: cs => Go.Expr.any fe fs c || Go.Expr.any fe fs v || Go.Stmt.anyList fe fs b ||
    Go.CommClause.anyList fe fs cs
  | .recv c _ _ l b :: cs => Go.Expr.any fe fs c || Go.Expr.anyList fe fs l || Go.Stmt.anyList fe fs b ||
    Go.CommClause.anyList fe fs cs
termination_by structural x => x
end

def skipFuncLit : Go.Expr → Visit
  | .funcLit _ _ _ _ => .skip
  | _ => .descend

/-- `callsRecoverDirectly` -/
def callsRecoverDirectly (body : List Go.Stmt) : Bool :=
  Go.Stmt.anyList (fun
    | .funcLit _ _ _ _ => .skip
    | .call (.ident "recover" (.builtin _) _) _ _ _ => .found
    | _ => .descend) (fun _ => .descend) body

/-- The body of the function or method `name` (`T.M` for a method) of the package. -/
def declBody (pkg : Go.Package) (name : String) : Option (List Go.Stmt) :=
  pkg.decls.findSome? fun
    | .func d =>
      let n := match d.recv with
        | some r => r.typeName ++ "." ++ d.name
        | none => d.name
      -- an `init` function is never `recovering`
      if n == name && !d.isInit then d.body else none
    | _ => none

/-- `ctx.recovering`: the function or method `name` of the package, not an `init` function, is
translated and its own body calls `recover()`. -/
def recovering (pkg : Go.Package) (name : String) : Bool :=
  match declBody pkg name with
  | some b => callsRecoverDirectly b
  | none => false

/-- `recoveringCallee`: the name of the function or method `fun` denotes, if it is one of the
package's that is `recovering`. -/
def recoveringCallee (pkg : Go.Package) (fun_ : Go.Expr) : Option String :=
  match fun_.unparen with
  | .ident n (.func p _) _ =>
    if p == pkg.path && recovering pkg n then some n else none
  | .fieldSel _ sel s _ =>
    if s.kind == .methodVal && s.localRecv != "" && recovering pkg (s.localRecv ++ "." ++ sel)
    then some (s.localRecv ++ "." ++ sel) else none
  | _ => none

/-- `usesDefer`: the body (outside function literals) has a `defer` statement. -/
def usesDefer (body : List Go.Stmt) : Bool :=
  Go.Stmt.anyList skipFuncLit (fun | .dfr _ => .found | _ => .descend) body

/-- `usesRecover`, `defersRecovering`: the body (outside function literals) defers a function
literal that calls `recover()` or a function or method that is `recovering`. -/
def defersRecovering (pkg : Go.Package) (body : List Go.Stmt) : Bool :=
  Go.Stmt.anyList skipFuncLit (fun
    | .dfr (.call (.funcLit _ _ b _) _ _ _) => if callsRecoverDirectly b then .found else .descend
    | .dfr (.call f _ _ _) => if (recoveringCallee pkg f).isSome then .found else .descend
    | _ => .descend) body


/-! ## `modelcheck` (`goose/modelcheck`): copies the semantics models by value, but gc may not

A port of goose's checks `Assign`, `Range` and `PackageVar` (R4 of
docs/design/unsafe-memory.md). The recursions are bounded by fuel (64), so that they reduce in
the kernel when a function's translation does. -/

namespace ModelCheck

def fuel : Nat := 64

/-- `under`: the underlying type, `none` for a type parameter. -/
def under (t : Ty) : M (Option Ty) := do
  match t.unaliasTop with
  | .typeParam _ _ => pure none
  | t => some <$> underlying t

/-- `List.allM` (core's is not exposed to modules, so the kernel could not unfold it in them). -/
def allM {α : Type} (p : α → M Bool) : List α → M Bool
  | [] => pure true
  | a :: as => do if ← p a then allM p as else pure false

/-- `List.anyM` -/
def anyM {α : Type} (p : α → M Bool) : List α → M Bool
  | [] => pure false
  | a :: as => do if ← p a then pure true else anyM p as

/-- `pointerFree` -/
def pointerFree : Nat → Ty → M Bool
  | 0, _ => pure false
  | n + 1, t => do
    match ← under t with
    | none => pure true
    | some (.basic k) => pure (k.isInteger || k.isFloat || k.isBoolean ||
        k == .complex64 || k == .complex128 || k == .untypedComplex)
    | some (.array _ e) => pointerFree n e
    | some (.struct fs _) => allM (fun (.mk _ ft _ _) => pointerFree n ft) fs
    | _ => pure false

/-- `mayBeMoved` -/
def mayBeMoved (t : Ty) : M Bool := do
  match ← under t with
  | none | some (.array _ _) => pure true
  | some (.struct _ _) => pointerFree fuel t
  | _ => pure false

/-- `containsMovable` -/
def containsMovable : Nat → Ty → M Bool
  | 0, _ => pure false
  | n + 1, t => do
    if ← mayBeMoved t then return true
    match ← under t with
    | some (.struct fs _) => anyM (fun (.mk _ ft _ _) => containsMovable n ft) fs
    | some (.tuple ts) => anyM (containsMovable n) ts
    | _ => pure false

/-- `rangesOverMemory` -/
def rangesOverMemory (t : Ty) : M Bool := do
  match ← under t with
  | none | some (.array _ _) | some (.slice _) => pure true
  | some (.pointer e) => do
    match ← under e with
    | none | some (.array _ _) => pure true
    | _ => pure false
  | _ => pure false

/-- `types.IdenticalIgnoreTags` -/
def identicalIgnoreTags (a b : Ty) : Bool :=
  let strip : Ty → Ty := fun t => match t.unalias with
    | .struct fs k => .struct (fs.map fun (.mk n ft e _) => .mk n ft e "") k
    | t => t
  Ty.beq (strip a) (strip b)

/-- `conversion`: `e` is a conversion `T(x)`; its operand. -/
def conversion : Go.Expr → Option Go.Expr
  | .paren x _ => conversion x
  | .call f [a] _ _ => if f.info.mode == .typexpr then some a else none
  | _ => none

/-- A conversion between types identical but for tags (`types.IdenticalIgnoreTags` of their
underlying types; either a type parameter). -/
def plainConversion (conv arg : Go.Expr) : M Bool := do
  match ← under arg.ty, ← under conv.ty with
  | some f, some t => pure (identicalIgnoreTags f t)
  | _, _ => pure true

/-- The builtin an identifier (in parentheses) names. -/
def builtinOf : Go.Expr → Option String
  | .paren x _ => builtinOf x
  | .ident _ (.builtin b) _ => some b
  | _ => none

/-- `callFree`: no call (but conversions, `len`, `cap`), receive, function or composite
literal. -/
def callFree (e : Go.Expr) : Bool :=
  !(e.any (fun x => match x with
      | .funcLit _ _ _ _ | .compositeLit _ _ _ => .found
      | .unary .arrow _ _ => .found
      | .call f _ _ _ =>
        if (conversion x).isSome then .descend
        else match builtinOf f with
          | some "len" | some "cap" => .descend
          | _ => .found
      | _ => .descend) (fun _ => .descend))

/-- `x` is a variable, a whole one: an identifier of one, or `pkg.V`. -/
def wholeVar : Go.Expr → Bool
  | .paren x _ => wholeVar x
  | .ident _ (.localVar _ _) _ | .ident _ (.pkgVar _) _ => true
  | .selector _ _ (.pkgVar _) _ => true
  | _ => false

/-- `isPlace` (and `addressable`, of a part): `e` names a part of memory. -/
def isPlace : Nat → Go.Expr → M Bool
  | 0, _ => pure false
  | n + 1, e => do
    match e with
    | .paren x _ => isPlace n x
    | .star _ _ => pure true
    | .fieldSel x _ s _ =>
      if s.kind != .fieldVal then pure false
      else if s.indirect then pure true
      else pure (wholeVar x || (← isPlace n x))
    | .index x _ _ =>
      if x.info.mode == .typexpr || x.info.mode == .novalue || x.info.mode == .builtin then return false
      match ← under x.ty with
      | none | some (.slice _) | some (.pointer _) => pure true
      | some (.array _ _) => pure (wholeVar x || (← isPlace n x))
      | _ => pure false
    | .call _ _ _ _ => match conversion e with
      | some a => if ← plainConversion e a then isPlace n a else pure false
      | none => pure false
    | _ => pure false

/-- `isSource` -/
def isSource (rhs : Go.Expr) : M Bool := do
  if let some a := conversion rhs then
    let fromSlice := match ← under a.ty with | none | some (.slice _) => true | _ => false
    let toArray := match ← under rhs.ty with | none | some (.array _ _) => true | _ => false
    if fromSlice && toArray then return true
  isPlace fuel rhs

/-- `base`: the expression whose memory `e` is part of, and whether it is call-free. -/
def base : Nat → Go.Expr → M (Option Go.Expr × Bool)
  | 0, e => pure (some e, callFree e)
  | n + 1, e => do
    match e with
    | .paren x _ => base n x
    | .star x _ => pure (some x, callFree x)
    | .fieldSel x _ s _ =>
      if s.kind != .fieldVal then return (some e, callFree e)
      if !s.indirect then return ← base n x
      match ← under x.ty with
      | some (.pointer _) => if s.index.length == 1 then pure (some x, callFree x) else pure (none, false)
      | _ => pure (none, false)
    | .index x i _ =>
      if !callFree i then return (none, false)
      match ← under x.ty with
      | some (.array _ _) => base n x
      | some (.slice _) | some (.pointer _) => pure (some x, callFree x)
      | _ => pure (none, false)
    | .call _ _ _ _ => match conversion e with
      | some a => if ← plainConversion e a then base n a else pure (some e, callFree e)
      | none => pure (some e, callFree e)
    | _ => pure (some e, callFree e)

/-- `freshBase`: `e` is part of a fresh object (a composite literal, `new`, `make`). -/
def freshBase (e : Go.Expr) : M Bool := do
  let (some b, _) ← base fuel e | return false
  let b := b.unparen
  let b := match b with
    | .unary .addr x _ => x.unparen
    | b => b
  match b with
  | .compositeLit _ _ _ => pure true
  | .call f _ _ _ => pure (match builtinOf f with | some "new" | some "make" => true | _ => false)
  | _ => pure false

mutual
/-- `types.ExprString`, of the expressions these checks compare and report. -/
def exprStr : Go.Expr → String
  | .ident n _ _ => n
  | .basicLit i => match i.val with
    | some (.int z) => toString z
    | some (.bool b) => toString b
    | _ => "_"
  | .paren x _ => "(" ++ exprStr x ++ ")"
  | .unary op x _ => (match op with
      | .neg => "-" | .pos => "+" | .not => "!" | .xor => "^" | .arrow => "<-" | .addr => "&") ++ exprStr x
  | .binary _ x y _ _ _ => exprStr x ++ " op " ++ exprStr y
  | .call f args _ _ => exprStr f ++ "(" ++ ", ".intercalate (exprStrList args) ++ ")"
  | .typeExpr i => i.ty.goString
  | .star x _ => "*" ++ exprStr x
  | .selector x s _ _ | .fieldSel x s _ _ => exprStr x ++ "." ++ s
  | .compositeLit _ _ i => i.ty.goString ++ "{…}"
  | .index x i _ => exprStr x ++ "[" ++ exprStr i ++ "]"
  | .indexList x _ => exprStr x ++ "[…]"
  | .slice x _ _ _ _ => exprStr x ++ "[:]"
  | .typeAssert x t _ => exprStr x ++ ".(" ++ t.goString ++ ")"
  | .funcLit _ _ _ _ => "func literal"
  | .unsupported w _ => w
termination_by structural e => e
def exprStrList : List Go.Expr → List String
  | [] => []
  | e :: es => exprStr e :: exprStrList es
termination_by structural e => e
end

mutual
/-- `types.ExprString l == types.ExprString r`: the same syntax (structurally, so that it
reduces in the kernel). -/
def exprEq : Go.Expr → Go.Expr → Bool
  | .ident n _ _, .ident m _ _ => n == m
  | .basicLit i, .basicLit j => i.val == j.val
  | .paren x _, .paren y _ => exprEq x y
  | .unary o x _, .unary p y _ => o == p && exprEq x y
  | .binary o x1 x2 _ _ _, .binary p y1 y2 _ _ _ => o == p && exprEq x1 y1 && exprEq x2 y2
  | .call f as _ _, .call g bs _ _ => exprEq f g && exprEqList as bs
  | .typeExpr i, .typeExpr j => Ty.beq i.ty j.ty
  | .star x _, .star y _ => exprEq x y
  | .selector x s _ _, .selector y t _ _ => s == t && exprEq x y
  | .fieldSel x s _ _, .fieldSel y t _ _ => s == t && exprEq x y
  | .index x i _, .index y j _ => exprEq x y && exprEq i j
  | _, _ => false
termination_by structural e => e
def exprEqList : List Go.Expr → List Go.Expr → Bool
  | [], [] => true
  | a :: as, b :: bs => exprEq a b && exprEqList as bs
  | _, _ => false
termination_by structural e => e
end

/-- `report` -/
def report (what : String) : String :=
  "modelcheck: " ++ what ++ "; the semantics copies by value, but gc does not when the two " ++
  "sides partially overlap (docs/design/unsafe-memory.md, R4); copy through a local variable instead"

/-- `Assign`: `lhs = rhs` copies, between two memory places that may overlap, a value whose
copy gc may move. -/
def assign (lhs rhs : List Go.Expr) : M (Option String) := do
  if lhs.length != rhs.length then return none
  for (l, r) in lhs.zip rhs do
    if !(← mayBeMoved l.ty) then continue
    if !(← isPlace fuel l) || !(← isSource r) then continue
    let (bl, okL) ← base fuel l
    let (br, okR) ← base fuel r
    let same := okL && okR && match bl, br with
      | some a, some b => exprEq a b
      | _, _ => false
    if same || (← freshBase l) || (← freshBase r) then continue
    return some (report s!"copy of {l.ty.goString} between two memory places ({exprStr l} = {exprStr r})")
  return none

/-- `Range`: `for k, v = range x` assigns into a memory place, from memory. -/
def range (value : Option Go.Expr) (define : Bool) (x : Go.Expr) : M (Option String) := do
  if define then return none
  let some v := value | return none
  if !(← mayBeMoved v.ty) || !(← isPlace fuel v) || (← freshBase v) || !(← rangesOverMemory x.ty) then
    return none
  return some (report s!"range assignment of {v.ty.goString} into a memory place ({exprStr v})")

/-- `inlinableCall` -/
def inlinableCall (e : Go.Expr) : M Bool := do
  match e.unparen with
  | c@(.call f _ _ i) =>
    if (conversion c).isSome || (builtinOf f).isSome then return false
    containsMovable fuel i.ty
  | _ => pure false

/-- `PackageVar`'s walk: the first part of the initializer `e` that gc may build in place by a
copy from memory. -/
def findInPlace : Nat → Go.Expr → M (Option Go.Expr)
  | 0, _ => pure none
  | n + 1, e => do
    let e := e.unparen
    if let some a := conversion e then return ← findInPlace n a
    if ← inlinableCall e then return some e
    let .compositeLit _ elts i := e | return none
    if let some (.map _ _) ← under i.ty then return none
    for el in elts do
      let v := (match el with | .kv _ v => v | .val v => v).unparen
      if let .compositeLit _ _ _ := v then
        if let some f ← findInPlace n v then return some f
        continue
      if (← mayBeMoved v.ty) && (← isSource v) && !(← freshBase v) then return some v
      if let some f ← findInPlace n v then return some f
    return none

/-- `PackageVar`: the initializer of a package variable whose part gc may build in place. -/
def packageVar (name : String) (rhs : Go.Expr) : M (Option String) := do
  let some f ← findInPlace fuel rhs | return none
  if ← inlinableCall f then
    return some (report s!"call {exprStr f} in the initializer of package variable {name}: gc may inline it and build its result, of type {f.ty.goString}, in place, copying parts of it from memory")
  return some (report s!"copy of {f.ty.goString} into part of package variable {name} ({exprStr f}), which gc builds in place")

end ModelCheck

/-- `breaksOut`'s visitor: an unlabeled `break` not inside a nested loop, switch or select. -/
def breakVisit : Go.Stmt → Visit
  | .forS _ _ _ _ | .range _ _ _ _ _ | .switch _ _ _ | .typeSwitch _ _ _ _ | .select _ => .skip
  | .brk => .found
  | _ => .descend

def isArray (c : Ctx) (t : Ty) : Bool :=
  match underlyingIn c t with
  | .ok (.array _ _) => true
  | _ => false

def isPointer (c : Ctx) (t : Ty) : Bool :=
  match underlyingIn c t with
  | .ok (.pointer _) => true
  | _ => false

/-- The variable whose storage `e` is part of (`loopVarEscapes`'s `root`). -/
def root (c : Ctx) : Go.Expr → Option Nat
  | .paren x _ => root c x
  | .ident _ (.localVar _ id) _ => some id
  | .fieldSel x _ s _ => if s.kind == .fieldVal && !s.indirect then root c x else none
  | .index x _ _ => if isArray c x.ty then root c x else none
  | _ => none

/-- `loopVarEscapes`: the nodes capture the variable `v` in a function literal or take its
address (or that of a field or array element of it). -/
def loopVarEscapes (c : Ctx) (v : Nat) (cond : Option Go.Expr) (post : Option Go.Stmt)
    (body : List Go.Stmt) : Bool :=
  let fe : Go.Expr → Visit := fun
    | .funcLit _ _ b _ =>
      if Go.Stmt.anyList (fun
          | .ident _ (.localVar false id) _ => if id == v then .found else .descend
          | _ => .descend) (fun _ => .descend) b then .found else .skip
    | .unary .addr x _ => if root c x == some v then .found else .descend
    | .slice x _ _ _ _ => if isArray c x.ty && root c x == some v then .found else .descend
    | .fieldSel x _ s _ =>
      if s.kind == .methodVal && s.ptrRecv && !isPointer c x.ty && root c x == some v then .found
      else .descend
    | _ => .descend
  Go.Expr.anyOpt fe (fun _ => .descend) cond || Go.Stmt.anyOpt fe (fun _ => .descend) post ||
    Go.Stmt.anyList fe (fun _ => .descend) body

/-- Whether `e` has a call or a channel receive (`rangeStmt`). -/
def hasCallOrRecv (e : Go.Expr) : Bool :=
  Go.Expr.any (fun
    | .call _ _ _ _ | .unary .arrow _ _ => .found
    | _ => .descend) (fun _ => .descend) e

/-- `rangeIterTypes` -/
def rangeIterTypes (t : Ty) : M (Option Ty × Option Ty) := do
  let u ← underlyingType t
  let u ← match u with
    | .pointer e => underlyingType e
    | u => pure u
  match u with
  | .map k v => pure (some k, some v)
  | .slice e | .array _ e => pure (some (.basic .int), some e)
  | .chan _ e => pure (some e, none)
  | .func (y :: _) _ _ => match ← underlying y with
    | .func ps _ _ => pure (ps[0]?, ps[1]?)
    | _ => nope "range over a function without a yield function"
  | .basic k =>
    if k.isString then pure (some (.basic .int), some (.basic .int32))
    else if k.isUntyped then pure (some (.basic .int), none)
    else pure (some t, none)
  | _ => pure (none, none)

/-! ### Assignments -/

/-- How an assignment stores to one of its left-hand sides (`assignFromTo`, and the
several-target forms of `assignStmtWith`). -/
inductive LhsPiece where
  /-- `_` -/
  | blank
  /-- a store of a value of type `t` to the address `addr` -/
  | store (t : Out.GoType) (addr : Out.Expr)
  /-- `m[k] = v`: the map key type, the map and the key -/
  | mapInsert (k : Out.GoType) (m key : Out.Expr)
  /-- with several targets, a map index: its map and key are bound to `$lm<i>`, `$lk<i>` first -/
  | multiMap (k : Out.GoType) (m key : Out.Expr)
  /-- with several targets, another one: its address is bound to `$l<i>` first -/
  | multiAddr (t : Out.GoType) (addr : Out.Expr)

def mapInsert (k : Out.GoType) (m key v : Out.Expr) : Out.Expr :=
  Out.apps (.prim (.mapInsert k)) [m, key, v]

/-- `assignFromTo` of a piece: store `rhs`, then `cont`. -/
def LhsPiece.assign (p : LhsPiece) (i : Nat) (rhs : Out.Expr) (cont : Option Out.Expr) : Out.Expr :=
  match p with
  | .blank => doSeq rhs cont
  | .store t a => doSeq (Out.store t a rhs) cont
  | .mapInsert k m key => doSeq (Perennial.Goose.mapInsert k m key rhs) cont
  | .multiMap k _ _ =>
    doSeq (Perennial.Goose.mapInsert k (.var ("$lm" ++ natStr i)) (.var ("$lk" ++ natStr i)) rhs) cont
  | .multiAddr t _ => doSeq (Out.store t (.var ("$l" ++ natStr i)) rhs) cont

/-- The type of an assignment's left-hand side, `none` for `_` (`ctx.typeOf`). -/
def lhsType : Go.Expr → Option Ty
  | .ident "_" _ _ => none
  | e => some e.ty

/-- The variables a define statement (or `var` spec) declares, wrapped around `e` (the
`scope` of `defineStmt`): each new variable is allocated with its zero value. -/
def defineScope (lhs : List Go.Expr) (inner : Option Out.Expr) : M Out.Expr := do
  let mut e := inner
  for l in lhs do
    match l with
    | .ident n (.localVar true _) i =>
      if n != "_" then
        e := some (← liftE (letE [n] (allocZero (← glangType i.ty)) e))
    | .ident _ _ _ => pure ()
    | _ => nope "defining a non-identifier"
  match e with
  | some r => pure r
  | none => nope "a declaration with nothing after it"

/-- `assignStmtWith`, after the translation of the left-hand sides (`pieces`) and of the
right-hand sides: `rhsVals` their values, or `destr` the one right-hand side with several
results; `rhsTys` the right-hand sides' types; `define` says whether to declare the new
variables (`defineStmt`). -/
def assignCore (lhs : List Go.Expr) (pieces : List LhsPiece) (rhsTys : List Ty)
    (rhsVals : List Out.Expr) (destr : Option Out.Expr) (define : Bool) (cont : Option Out.Expr) :
    M Out.Expr := do
  let scope (e : Option Out.Expr) : M Out.Expr :=
    if define then defineScope lhs e
    else match e with
      | some e => pure e
      | none => nope "an assignment with nothing to assign"
  if rhsVals.isEmpty && destr.isNone then return ← scope cont
  let n := lhs.length
  let mut stores := cont
  for i in (List.range n).reverse do
    stores := some ((pieces.getD i .blank).assign i (.var ("$r" ++ natStr i)) stores)
  let mut e ← scope stores
  let rhsTypes : List Ty := rhsTys.flatMap fun
    | .tuple ts => ts
    | t => [t]
  let vals := match destr with
    | some _ => (List.range n).map (fun i => Out.Expr.var ("$ret" ++ natStr i))
    | none => rhsVals
  for i in (List.range n).reverse do
    e := let1 ("$r" ++ natStr i)
      (← implicitConversion (rhsTypes.getD i default) (lhsType (lhs.getD i default))
        (vals.getD i default)) e
  if let some v := destr then
    if n > 0 then
      e ← liftE (letE ((List.range n).map (fun i => "$ret" ++ natStr i)) v (some e))
  -- the left-hand operands are evaluated first, in order ($l0 outermost)
  for i in (List.range n).reverse do
    match pieces.getD i .blank with
    | .multiMap _ m k => e := let1 ("$lm" ++ natStr i) m (let1 ("$lk" ++ natStr i) k e)
    | .multiAddr _ a => e := let1 ("$l" ++ natStr i) a e
    | _ => pure ()
  pure e

/-- `returnStmt`, after the translation of the results `es` (with their types). -/
def returnCore (es : List (Out.Expr × Ty)) (cont : Option Out.Expr) : M Out.Expr := do
  if es.isEmpty then return retE .unit
  let expected := (← read).results.map (·.ty)
  let (vals, destructure) ← match es, expected with
    | [(e, .tuple ts)], _ :: _ :: _ =>
      pure ((List.range ts.length).map (fun i => (Out.Expr.var ("$ret" ++ natStr i), ts.getD i default)),
        some (e, ts.length))
    | es, _ => pure (es, none)
  if vals.length != expected.length then nope "return with the wrong number of values"
  let mut exprs : List Out.Expr := []
  for ((v, t), et) in vals.zip expected do
    exprs := exprs ++ [← implicitConversion t (some et) v]
  let mut ret := retE .unit
  for i in (List.range exprs.length).reverse do
    ret := doSeq (store (← glangType (expected.getD i default)) (.var ("$res" ++ natStr i)) (.var ("$r" ++ natStr i)))
      (some ret)
  for i in (List.range exprs.length).reverse do
    ret := let1 ("$r" ++ natStr i) (exprs.getD i default) ret
  if let some (e, k) := destructure then
    ret ← liftE (letE ((List.range k).map (fun i => "$ret" ++ natStr i)) e (some ret))
  pure (seqE ret cont)

/-- `wrapFuncBody`: run `body` with `with_defer_recover:`, `with_defer:` or `exceptionDo`,
with each result allocated around it, and return the results' values. -/
def wrapFuncBody (body : Out.Expr) (results : List Go.Param) (defers recovers : Bool) :
    M Out.Expr := do
  let body : Out.Expr :=
    if recovers then .app (.prim .wrapDeferRecover) (Out.lam ["$defer", "$panic"] body)
    else if defers then .app (.prim .wrapDefer) (Out.lam ["$defer"] body)
    else .app (.prim .exceptionDo) body
  let mut vals : List Out.Expr := []
  for i in List.range results.length do
    vals := vals ++ [load (← glangType (results.getD i default).ty) (.var ("$res" ++ natStr i))]
  let mut e := Out.Expr.seq body (Out.tuple vals)
  for i in (List.range results.length).reverse do
    let r := results.getD i default
    let t ← glangType r.ty
    let mut name := ("$res" ++ natStr i)
    if r.name != "" && r.name != "_" then
      name := r.name
      e := let1 ("$res" ++ natStr i) (.var r.name) e
    e := let1 name (allocZero t) e
  pure e

/-- The type of the elements of a channel. -/
def chanElem (t : Ty) : M Ty := do
  match ← underlyingType t with
  | .chan _ e => pure e
  | _ => nope "expected channel type"

/-- `getIndexType` -/
def indexType (t : Ty) : M Ty := do
  match ← underlyingType t with
  | .slice _ | .array _ _ => pure (.basic .int)
  | .map k _ => pure k
  | _ => unsupported "unexpected type for indexing"

/-- What an expression is translated for (`expr`, `exprAddr`, `exprSpecial`). -/
inductive Kind where
  /-- `expr`: its value -/
  | val
  /-- `exprAddr`: its address -/
  | addr
  /-- `exprSpecial e multipleBindings`: its value, by its syntax -/
  | special (mb : Bool)

/-- `expr` (a variable's value is a load from its address) and `exprSpecial` (which first
translates a floating-point constant as one) of an expression of info `i`, given its address
and its translation by syntax. -/
def dispatch (k : Kind) (i : Info) (addr : M Out.Expr) (special : Bool → M Out.Expr) :
    M Out.Expr := do
  let special (mb : Bool) : M Out.Expr := do
    if let some e ← floatConstant? i then return e
    special mb
  match k with
  | .addr => addr
  | .val => if i.mode == .variable then do pure (load (← glangType i.ty) (← addr)) else special false
  | .special mb => special mb

/-- The binding of a composite literal's element (`compositeBinding`). -/
abbrev Bindings := List (String × Out.Expr)

/-- A switch clause, translated: its conditions (`none` for `default:`) and body. -/
abbrev SwClause := Option (List Out.Expr) × Out.Expr

/-- A select clause, translated. -/
inductive SelClause where
  | dflt (body : Out.Expr)
  | send (elem : Out.GoType) (ch v : Out.Expr) (body : Out.Expr)
  | recv (elem : Out.GoType) (ch : Out.Expr) (body : Out.Expr)

/-- `stmtList` of the translated statements `seq` (`stmtsSeq`), then `cont`. -/
def stmtList (seq : Option Out.Expr) (cont : Option Out.Expr) : Out.Expr :=
  match seq, cont with
  | none, none => doE .unit
  | none, some k => k
  | some e, cont => seqE e cont

/-- The range loop over `$range`, the value of the range expression `x` (translated `xE`), with
the body `body` (`rangeStmt`); and whether `$range` is still to be bound to `xE` (`evalRange`). -/
def rangeLoop (x : Go.Expr) (xE : Out.Expr) (hasValue : Bool) (body : Out.Expr) :
    M (Out.Expr × Bool) := do
  let t ← underlyingType x.ty
  let (isPtr, t) ← match t with
    | .pointer e => do pure (true, ← underlyingType e)
    | t => pure (false, t)
  let rng : Out.Expr := .var "$range"
  match t with
  | .map k v => pure (Out.apps (.prim (.mapForRange (← glangType k) (← glangType v))) [rng, Out.lam ["$key", "$value"] body], true)
  | .slice e => pure (Out.apps (.prim (.sliceForRange (← glangType e))) [rng, Out.lam ["$key", "$value"] body], true)
  | .func (y :: _) _ _ =>
    let arity ← match ← underlying y with
      | .func ps _ _ => pure ps.length
      | _ => nope "range over a function without a yield function"
    pure (Out.apps (.prim (.funcForRange arity)) [rng, Out.lam (["$key", "$value"].take arity) body], true)
  | .chan _ e => pure (Out.apps (.prim (.chanForRange (← glangType e))) [rng, Out.lam ["$key"] body], true)
  | .array n e =>
    if hasValue then
      let eg ← glangType e
      let p : Out.Prim := if isPtr then .arrayForRangePtr n eg else .arrayForRange n eg
      pure (Out.apps (.prim p) [rng, Out.lam ["$key", "$value"] body], true)
    else
      -- the range expression's own type is an array or a pointer to one (`staticArrayLen`)
      let static ← match ← underlying x.ty with
        | .array _ _ => pure true
        | .pointer pe => do match ← underlying pe with
          | .array _ _ => pure true
          | _ => pure false
        | _ => pure false
      pure (.app (.prim (.arrayForRangeIndex n)) (Out.lam ["$key"] body), !static || hasCallOrRecv x)
  | .basic k =>
    if !isPtr && k.isString then
      return (Out.apps (.prim .stringForRange) [rng, Out.lam ["$key", "$value"] body], true)
    if isPtr || !k.isInteger || isTypeParam x.ty then
      unsupported "range over a type that is not an integer, string, function, map, slice, channel or array"
    let nT : Ty := if k.isUntyped then .basic .int else x.ty
    let ty ← glangType nT
    let one ← match ← underlying nT with
      | .basic .uint64 | .basic .int64 | .basic .int | .basic .uint => pure (Out.Lit.w64 1)
      | .basic .uint32 | .basic .int32 => pure (.w32 1)
      | .basic .uint8 | .basic .int8 => pure (.w8 1)
      | _ => unsupported "range over an integer of this type"
    let cell : Out.Expr := .var "$range_i"
    let ld := load ty cell
    let e := let1 "$range_i" (allocZero ty)
      (Out.forLoop (Out.goOp .lt ty ld rng) (let1 "$key" ld body)
        (doSeq (store ty cell (Out.goOp .plus ty ld (.lit one))) (some .unit)))
    if k.isUntyped then
      -- bind `$range` to the constant as an `int`
      return (let1 "$range" (← implicitConversion x.ty (some nT) xE) e, false)
    pure (e, true)
  | _ => unsupported "range over a type that is not an integer, string, function, map, slice, channel or array"

/-- `indexExpr`'s address form (`exprAddr` of `x[idx]`), given `x`'s address and value and
`idx`'s value. -/
def indexAddrCore (x idx : Go.Expr) (xAddr xVal idxVal : M Out.Expr) : M Out.Expr := do
  -- IndexRef of a slice takes the slice value, of an array the array's address
  let (target, targetTy) ← match ← underlyingType x.ty with
    | .array _ _ => do pure (← xAddr, x.ty)
    | .pointer pe => do
      -- p[i] for p a pointer to an array indexes *p
      let tt ← match ← underlyingType pe with
        | .array _ _ => pure pe
        | _ => pure x.ty
      pure (← xVal, tt)
    | _ => do pure (← xVal, x.ty)
  let it ← indexType targetTy
  pure (instrApp (.indexRef (← glangType targetTy))
    (.pair target (← implicitConversion idx.ty (some it) (← idxVal))))

/-- `selectorExprAddr` of a field or method selector `x.sel`, given `x`'s address and value. -/
def selAddrCore (x : Go.Expr) (s : Go.Selection) (xAddr xVal : M Out.Expr) : M Out.Expr := do
  match s.kind with
  | .fieldVal =>
    if x.info.mode == .variable then
      let (_, e) ← fieldAddrSelection s.index s.recv (← xAddr)
      pure e
    else
      let (idx, t, e) ← fieldSelection s.index s.recv (← xVal)
      if idx.isEmpty then nope "expected addressable expression"
      let (_, e) ← fieldAddrSelection idx t e
      pure e
  | .methodVal => nope "method val is not addressable"
  | .methodExpr => nope "method expr is not addressable"

/-- `methodVal`: the method `name` of `x` (the selection `s`), given `x`'s address and value:
if `x` is addressable and `&x`'s method set has the method, `x.m` is `(&x).m`. -/
def methodValCore (x : Go.Expr) (s : Go.Selection) (name : String) (xAddr xVal : M Out.Expr) :
    M Out.Expr := do
  -- the receiver's type without its aliases at the top; `x` translated as a value first, as
  -- `methodVal` does
  let v ← xVal
  let (rt, recv) ← if x.info.mode == .variable && s.addrHasMethod then do pure (Ty.pointer x.ty.unaliasTop, ← xAddr)
    else pure (x.ty.unaliasTop, v)
  pure (.app (.instr (.methodResolve (← glangType rt) name)) recv)

/-- `selectorExpr` of a field selection `x.sel` that is not addressable, given `x`'s address
and value. -/
def fieldValCore (x : Go.Expr) (s : Go.Selection) (xAddr xVal : M Out.Expr) : M Out.Expr := do
  let (idx, t, e) ← if x.info.mode == .variable then do pure (s.index, s.recv, ← xAddr)
    else fieldSelection s.index s.recv (← xVal)
  if idx.isEmpty then return e
  let (t, e) ← fieldAddrSelection idx t e
  pure (load (← glangType t) e)

/-- The composite literal of type `t` with elements `els`, its elements' values bound
first (`compositeLiteral`). -/
def compositeResult (t : Ty) (els : List Out.KeyedElement) (bs : Bindings) : M Out.Expr := do
  let mut e : Out.Expr := .app (.instr (.compositeLiteral (← glangType t))) (.litValue els)
  for (n, v) in bs.reverse do
    e := let1 n v e
  pure e

/-- An element key of a composite literal of type `litTy` that is an integer constant, for
an array or slice literal (`KeyInteger`). -/
def keyInteger (litTy : Ty) (key : Go.Expr) : M (Option Int) := do
  match ← underlyingType litTy with
  | .array _ _ | .slice _ => match key.info.val with
    | some (.int z) => pure (some z)
    | some (.float n 1) => pure (some n)
    | _ => pure none
  | _ => pure none

/-- Whether a call is `append(s, t...)` or `copy(...)` (`appendWithEllipsis`, `isCopy`). -/
def firstParamTy (fn : Go.Expr) (ell : Bool) : Bool :=
  if fn.info.mode != .builtin then false
  else match fn.unparen with
    | .ident "append" _ _ => ell
    | .ident "copy" _ _ => true
    | _ => false

def deferType : Out.GoType := .alias "deferType" (.func (.mk [] false []))

/-- `deferStmt`, after the translation of the deferred function (`funE`) and of the call's
arguments: `$f` runs before the deferred functions already registered. -/
def deferCore (fnTy : Ty) (funE : Out.Expr) (args : List (Out.Expr × Ty)) (ell fpt : Bool)
    (recover : Bool) (cont : Option Out.Expr) : M Out.Expr := do
  let cargs ← callArgs fnTy
  let cargs := if recover then .var "$panic" :: (if cargs.isEmpty then [.unit] else cargs) else cargs
  let body := Out.lam [] (.seq (Out.call (.var "$f") cargs) (Out.call (.var "$oldf") [.unit]))
  let st := store deferType (.var "$defer") (let1 "$oldf" (load deferType (.var "$defer")) body)
  let e ← callPrelude fnTy args ell fpt (let1 "$f" funE st)
  pure (doSeq e cont)

/-- `stmtList` with a final `fallthrough` continuing with `next` (`switchStmt`). -/
def swBody (seq : Option Out.Expr) (ft : Bool) (next : Option Out.Expr) : M Out.Expr := do
  if ft then
    let some n := next | nope "fallthrough in the last clause of a switch"
    pure (stmtList seq (some n))
  else pure (stmtList seq none)

mutual
/-- `expr` (`k = .val`), `exprAddr` (`.addr`) and `exprSpecial` (`.special mb`). -/
def tr (k : Kind) : Go.Expr → M Out.Expr
  | .ident n o i => dispatch k i (identAddr n i o) fun mb => identExpr n o i mb
  | .basicLit i => dispatch k i (unsupported "address of a literal") fun _ => do
    match i.val with
    | some v => constantLiteral i.ty v i.bits
    | none => nope "a literal with no value"
  | .paren x i => dispatch k i (tr .addr x) fun _ => tr .val x
  | .star x i => dispatch k i (tr .val x) fun _ => do
    -- derefExpr
    let et ← match ← underlyingType x.ty with
      | .pointer e => pure e
      | _ => nope "expected pointer type"
    pure (load (← glangType et) (← tr .val x))
  | .unary op x i =>
    -- the recursive translations of `x`, bound before the `match` on it
    let vx := tr .val x
    let ax := tr .addr x
    dispatch k i (unsupported "address of a unary expression") fun mb => do
    match op, x with
    | .not, _ => pure (Out.notE (← vx))
    | .addr, .compositeLit _ elts ci => do
      -- &T{...}
      let (els, bs) ← compElts ci.ty [] elts
      pure (instrApp (.alloc (← glangType ci.ty)) (← compositeResult ci.ty els bs))
    | .addr, _ => ax
    | .arrow, _ => do
      let r : Out.Expr := .app (.prim (.chanReceive (← glangType (← chanElem x.ty)))) (← vx)
      pure (if mb then r else .fst r)
    | op, _ => do
      let o : Out.UnOp := match op with
        | .neg => .neg | .pos => .pos | _ => .complement
      let e := instrApp (.goUnOp o (← glangType x.ty)) (← vx)
      implicitConversion x.ty (some i.ty) e
  | .binary op x y xy yx i => dispatch k i (unsupported "address of a binary expression") fun _ => do
    binExprCore op x.ty y.ty xy yx (tr .val x) (tr .val y) i
  | .call fn args ell i =>
    let vfn := tr .val fn
    dispatch k i (unsupported "address of a call") fun _ => do
    match fn.info.mode with
    | .typexpr =>
      -- conversionExpr
      match args with
      | [a] =>
        if isTypeParam fn.ty then
          -- T(c) of a float constant c is c's exact value represented at the type argument
          if let some (.float n d) := a.info.val then
            return ← implicitConversion (.basic .untypedFloat) (some fn.ty) (.lit (.rat n d))
        implicitConversion a.ty (some fn.ty) (← tr .val a)
      | _ => nope "expect exactly one argument in a conversion"
    | _ =>
      if let some v := i.val then return ← constantLiteral i.ty v i.bits
      if fn.info.mode == .builtin then
        -- maybeHandleSpecialBuiltin
        match fn with
        | .selector _ s _ _ =>
          -- unsafe.{Add,Slice,SliceData,String}: a call of «unsafe».<Name> at the types of
          -- its operands; unsafe.StringData is refused (the model keeps a string as a value)
          if s == "StringData" then unsupported "unsafe.StringData"
          if s == "Add" || s == "Slice" || s == "String" || s == "SliceData" then
            let tys ← match s, fn.ty with
              | "Slice", .func (.pointer e :: p1 :: _) _ _ => do pure [← glangType e, ← glangType p1]
              | "SliceData", .func (.slice e :: _) _ _ => do pure [← glangType e]
              | "Add", .func (_ :: p1 :: _) _ _ | "String", .func (_ :: p1 :: _) _ _ => do
                pure [← glangType p1]
              | _, _ => nope s!"unsafe.{s} with unexpected parameter types"
            let f := Out.funcResolve ("unsafe." ++ s) tys
            return ← callPrelude fn.ty (← exprList args) ell false (Out.call f (← callArgs fn.ty))
          else unsupported "builtin that isn't an ident"
        | .ident "make" _ _ => match fn.ty, args with
          | .func (p0 :: _) _ _, [_] =>
            pure (Out.call (Out.funcResolve "make1" [← glangType p0]) [])
          | .func (p0 :: _) _ _, [_, a1] => do
            pure (Out.call (Out.funcResolve "make2" [← glangType p0])
              [← implicitConversion a1.ty (some (.basic .int)) (← tr .val a1)])
          | .func (p0 :: _) _ _, [_, a1, a2] => do
            pure (Out.call (Out.funcResolve "make3" [← glangType p0])
              [← implicitConversion a1.ty (some (.basic .int)) (← tr .val a1),
               ← implicitConversion a2.ty (some (.basic .int)) (← tr .val a2)])
          | _, _ => nope "Too many or too few arguments to make"
        | .ident "new" _ _ => match args with
          | [a] =>
            if a.info.mode == .typexpr then do
              let ty ← glangType a.info.ty
              pure (instrApp (.alloc ty) (instrApp (.zeroVal ty) .unit))
            else do pure (instrApp (.alloc (← glangType a.ty)) (← tr .val a))
          | _ => nope "new with not one argument"
        | .ident "recover" _ _ => do
          let cell := (← read).recoverCell
          if cell == "" then
            unsupported ("recover() is supported only directly in a function or method " ++
              "declaration or in a function literal deferred by a defer statement")
          pure (.app (.prim .recoverPanic) (.var cell))
        | .ident _ _ _ =>
          callPrelude fn.ty (← exprList args) ell (firstParamTy fn ell)
            (Out.call (← vfn) (← callArgs fn.ty))
        | _ => unsupported "builtin that isn't an ident"
      else
        callPrelude fn.ty (← exprList args) ell (firstParamTy fn ell)
          (Out.call (← vfn) (← callArgs fn.ty))
  | .typeExpr _ => nope "a type used as a value"
  | .selector _ sel o i => dispatch k i
    (match o with
      | .pkgVar p => do
        checkNotSkipped p sel i.pos
        pure (.app (.instr (.globalVarAddr (p ++ "." ++ sel))) .unit)
      | _ => unsupported "address of external package selection that is not a variable")
    fun _ => do
      match o with
      | .func p targs => pure (Out.funcResolve (p ++ "." ++ sel) (← glangTypes targs))
      | .const _ _ _ => match i.val with
        | some v => constantLiteral i.ty v i.bits
        | none => nope "a constant with no value"
      | .pkgVar _ => nope "global variable from external package should be handled by exprAddr"
      | _ => unsupported "a qualified identifier that is not a function, constant or variable"
  | .fieldSel x sel s i => dispatch k i (selAddrCore x s (tr .addr x) (tr .val x)) fun _ =>
    match s.kind with
    | .methodExpr => unsupported "method expr"
    | .fieldVal => fieldValCore x s (tr .addr x) (tr .val x)
    | .methodVal => methodValCore x s sel (tr .addr x) (tr .val x)
  | .compositeLit ht elts i => dispatch k i (unsupported "address of a composite literal") fun _ => do
    if !ht then nope "a composite literal without its type outside a composite literal"
    let (els, bs) ← compElts i.ty [] elts
    compositeResult i.ty els bs
  | .index x idx i => dispatch k i (indexAddrCore x idx (tr .addr x) (tr .val x) (tr .val idx))
    fun mb => do
      match ← underlyingType x.ty with
      | .map kt vt =>
        let kg ← glangType kt
        let vg ← glangType vt
        let f : Out.Prim := if mb then .mapLookup2 kg vg else .mapLookup1 kg vg
        pure (Out.apps (.prim f) [← tr .val x, ← implicitConversion idx.ty (some kt) (← tr .val idx)])
      | .func _ _ _ => tr .val x  -- an instantiation `f[T]`
      | _ => pure (instrApp (.index (← glangType x.ty))
        (.pair (← tr .val x) (← implicitConversion idx.ty (some (.basic .int)) (← tr .val idx))))
  | .indexList x i => dispatch k i (unsupported "address of an instantiation") fun _ => tr .val x
  | .slice x lo hi mx i => dispatch k i (unsupported "address of a slice expression") fun _ => do
    -- sliceExpr: a slice of a pointer to an array p is a slice of *p, whose address is p
    let (isPtr, xT) := match ← underlyingType x.ty with
      | .pointer e => (true, e)
      | _ => (false, x.ty)
    let ty ← glangType xT
    let arr ← match ← underlyingType xT with
      | .array n _ => pure (some n)
      | _ => pure none
    let (xE, high) ← match isPtr, arr with
      | true, some n => do pure (← tr .val x, Out.Expr.lit (.w64 n))
      | false, some n => do pure (← tr .addr x, Out.Expr.lit (.w64 n))
      | true, none => nope "a slice of a pointer to a non-array"
      | false, none => do pure (← tr .val x, Out.Expr.app (Out.funcResolve "len" [ty]) (.var "$s"))
    let int : Ty := .basic .int
    let low ← match lo with
      | none => pure (Out.Expr.lit (.w64 0))
      | some l => do implicitConversion l.ty (some int) (← tr .val l)
    let high ← match hi with
      | none => pure high
      | some h => do implicitConversion h.ty (some int) (← tr .val h)
    match mx with
    | some m => do
      let me ← implicitConversion m.ty (some int) (← tr .val m)
      pure (let1 "$s" xE (instrApp (.fullSlice ty) (Out.tuple [.var "$s", low, high, me])))
    | none => pure (let1 "$s" xE (instrApp (.slice ty) (Out.tuple [.var "$s", low, high])))
  | .typeAssert x t i => dispatch k i (unsupported "address of a type assertion") fun mb => do
    let ty ← glangType t
    pure (instrApp (if mb then .typeAssert2 ty else .typeAssert ty) (← tr .val x))
  | .funcLit params results body i => dispatch k i (unsupported "address of a function literal")
    fun _ => do
      let c ← read
      let cell := if c.funcLitDeferred then
          (if callsRecoverDirectly body && defersRecovering c.pkg body then "$recover" else "$panic")
        else ""
      withReader (fun c => { c with results, recoverCell := cell, funcLitDeferred := false }) do
        let mut b ← stmts none body none
        for p in params do
          if p.name != "_" && p.name != "" then
            b := let1 p.name (instrApp (.alloc (← glangType p.ty)) (.var p.name)) b
        b ← wrapFuncBody b results (usesDefer body) (defersRecovering c.pkg body)
        if cell == "$recover" then
          b := let1 "$recover" (.var "$panic") b
        pure (Out.lam (params.map (·.name)) b)
  | .unsupported w _ => unsupported w
termination_by structural e => e

/-- `expr` of each expression, with its type. -/
def exprList : List Go.Expr → M (List (Out.Expr × Ty))
  | [] => pure []
  | e :: es => do pure ((← tr .val e, e.ty) :: (← exprList es))
termination_by structural x => x

/-- The elements of a composite literal of type `litTy` (`compositeLiteralWithBindings`), with
the bindings of their values `bs` so far. -/
def compElts (litTy : Ty) (bs : Bindings) : List Go.Elt → M (List Out.KeyedElement × Bindings)
  | [] => pure ([], bs)
  | el :: rest => do
    let (ke, bs) ← match el with
      | .kv key value => do
        let vkey := tr .val key
        let vvalue := tr .val value
        let (k, bs) ← match key with
          | .ident n .field _ => pure (Out.Key.field n, bs)
          | .compositeLit false kelts ki => do
            match ← keyInteger litTy key with
            | some z => pure (Out.Key.integer z, bs)
            | none => do
              let (ls, bs) ← compElts ki.ty bs kelts
              pure (Out.Key.litValue ls, bs)
          | _ => do
            match ← keyInteger litTy key with
            | some z => pure (Out.Key.integer z, bs)
            | none => do
              let name := "$k" ++ natStr bs.length
              let ke ← vkey
              pure (Out.Key.expression (← glangType key.ty) (.var name), bs ++ [(name, ke)])
        let (v, bs) ← match value with
          | .compositeLit false velts vi => do
            let (ls, bs) ← compElts vi.ty bs velts
            pure (Out.Element.litValue ls, bs)
          | _ => do
            let name := "$v" ++ natStr bs.length
            let ve ← vvalue
            pure (Out.Element.expression (← glangType value.ty) (.var name), bs ++ [(name, ve)])
        pure (Out.KeyedElement.mk (some k) v, bs)
      | .val value => do
        let vvalue := tr .val value
        let (v, bs) ← match value with
          | .compositeLit false velts vi => do
            let (ls, bs) ← compElts vi.ty bs velts
            pure (Out.Element.litValue ls, bs)
          | _ => do
            let name := "$v" ++ natStr bs.length
            let ve ← vvalue
            pure (Out.Element.expression (← glangType value.ty) (.var name), bs ++ [(name, ve)])
        pure (Out.KeyedElement.mk none v, bs)
    let (kes, bs) ← compElts litTy bs rest
    pure (ke :: kes, bs)
termination_by structural x => x

/-- How an assignment stores to the left-hand side `l` (`assignFromTo`, or with several
targets, `multi`, `assignStmtWith`'s forms). -/
def lhsPiece (multi : Bool) : Go.Expr → M LhsPiece
  | .ident "_" _ _ => pure .blank
  | .ident n o i => do pure (.store (← glangType i.ty) (← identAddr n i o))
  | .index x idx i => do
    match ← underlyingType x.ty with
    | .map kt _ => do
      let kg ← glangType kt
      let m ← tr .val x
      let key ← implicitConversion idx.ty (some kt) (← tr .val idx)
      pure (if multi then .multiMap kg m key else .mapInsert kg m key)
    | _ => do
      let a ← indexAddrCore x idx (tr .addr x) (tr .val x) (tr .val idx)
      let t ← glangType i.ty
      pure (if multi then .multiAddr t a else .store t a)
  | .paren x i => do
    if multi then
      if let .index y _ _ := x.unparen then
        if let .map _ _ ← underlyingType y.ty then
          unsupported "a parenthesized map index as one of several assignment targets"
    let a ← tr .addr x
    let t ← glangType i.ty
    pure (if multi then .multiAddr t a else .store t a)
  | .star x i => do
    let a ← tr .val x
    let t ← glangType i.ty
    pure (if multi then .multiAddr t a else .store t a)
  | .fieldSel x _ s i => do
    let a ← selAddrCore x s (tr .addr x) (tr .val x)
    let t ← glangType i.ty
    pure (if multi then .multiAddr t a else .store t a)
  | .selector _ sel (.pkgVar p) i => do
    checkNotSkipped p sel i.pos
    let a : Out.Expr := .app (.instr (.globalVarAddr (p ++ "." ++ sel))) .unit
    let t ← glangType i.ty
    pure (if multi then .multiAddr t a else .store t a)
  | _ => unsupported "address of unknown expression"
termination_by structural x => x

def lhsPieces (multi : Bool) : List Go.Expr → M (List LhsPiece)
  | [] => pure []
  | l :: ls => do pure ((← lhsPiece multi l) :: (← lhsPieces multi ls))
termination_by structural x => x

/-- The right-hand sides of an assignment: their values, or (`multiRet`, a single call with
several results) the call, translated by `exprSpecial e true`. -/
def rhsTrans (multiRet : Bool) : List Go.Expr → M (List Out.Expr × Option Out.Expr)
  | [] => pure ([], none)
  | r :: rs => do
    if multiRet then return ([], some (← tr (.special true) r))
    let (vs, _) ← rhsTrans multiRet rs
    pure ((← tr .val r) :: vs, none)
termination_by structural x => x

/-- The conditions of a switch case's expressions (`getCond`), for the tag type `tagTy`. -/
def caseConds (tagTy : Ty) : List Go.Expr → List (Bool × Bool) → M (List Out.Expr)
  | [], _ => pure []
  | e :: es, as => do
    let (a1, a2) := as.headD (false, false)
    let eqT ← typeJoin e.ty tagTy a1 a2
    let c := Out.goOp .equals (← glangType eqT)
      (← implicitConversion tagTy (some eqT) (.var "$sw"))
      (← implicitConversion e.ty (some eqT) (← tr .val e))
    pure (c :: (← caseConds tagTy es as.tail))
termination_by structural x => x

/-- The clauses of a switch statement: each one's conditions (`none` for `default`) and body,
a body ending in `fallthrough` continuing with the next one's. -/
def swClauses (tagTy : Ty) : List Go.CaseClause → M (List SwClause)
  | [] => pure []
  | .mk l as body :: rest => do
    let restR ← swClauses tagTy rest
    let (seq, ft) ← stmtsSeqFT body
    let b ← swBody seq ft (restR.head?.map (·.2))
    let conds ← match l with
      | none => pure none
      | some es => some <$> caseConds tagTy es as
    pure ((conds, b) :: restR)
termination_by structural x => x

/-- The clauses of a type switch: each one's types (`none` for `default`) and body. -/
def tsClauses : List Go.CaseClause → M (List (Option (List Ty) × Out.Expr))
  | [] => pure []
  | .mk l _ body :: rest => do
    pure ((l.map (·.map (·.ty)), ← stmts none body none) :: (← tsClauses rest))
termination_by structural x => x

/-- The clauses of a select statement. -/
def selClauses : List Go.CommClause → M (List SelClause)
  | [] => pure []
  | c :: cs => do
    let r ← match c with
      | .dflt body => do pure (SelClause.dflt (← stmts none body none))
      | .send ch v body => do
        let et ← chanElem ch.ty
        pure (.send (← glangType et) (← tr .val ch) (← implicitConversion v.ty (some et) (← tr .val v))
          (← stmts none body none))
      | .recv ch ri asg lhs body => do
        let body0 ← stmts none body none
        let b ← match asg with
          | none => pure body0
          | some define => do
            -- the assignment of the received `$recvVal`, of the receive's type
            let pieces ← lhsPieces (lhs.length > 1) lhs
            let (vals, destr) : List Out.Expr × Option Out.Expr :=
              if lhs.length == 1 then ([.fst (.var "$recvVal")], none) else ([], some (.var "$recvVal"))
            assignCore lhs pieces [ri.ty] vals destr define (some body0)
        pure (.recv (← glangType (← chanElem ch.ty)) (← tr .val ch) (Out.lam ["$recvVal"] b))
    pure (r :: (← selClauses cs))
termination_by structural x => x

/-- A range statement's key or value variable `kx`, bound to `v` (`$key` or `$value`) of type
`t` around `body`: allocated in the body if it escapes, else assigned, and returned to be
allocated once before the loop if the statement declares it. -/
def rangeVar (define : Bool) (v : String) (t : Option Ty) (rangeBody : List Go.Stmt)
    (body : Out.Expr) : Option Go.Expr → M (Out.Expr × Option (String × Ty))
  | none => pure (body, none)
  | some kx => do
    let c ← read
    match kx with
    | .ident n (.localVar true id) i =>
      if define && n != "_" && loopVarEscapes c id none none rangeBody then
        perIterationLoopVar n
        return (let1 n (instrApp (.alloc (← glangType i.ty)) (.var v)) body, none)
    | _ => pure ()
    let shared : Option (String × Ty) := match kx with
      | .ident n _ i => if define && n != "_" then some (n, i.ty) else none
      | _ => none
    let some t := t | nope "a range variable without a type"
    let p ← lhsPiece false kx
    pure (p.assign 0 (← implicitConversion t (lhsType kx) (.var v)) (some body), shared)
termination_by structural x => x

/-- `ctx.stmt s cont` (with the label of a labeled for or range statement): `s`, then `cont`
(`none`: `s` ends a block). -/
def stmt (label : Option String) : Go.Stmt → Option Out.Expr → M Out.Expr
  | .expr x, cont => do pure (doSeq (← tr .val x) cont)
  | .ret rs, cont => do returnCore (← exprList rs) cont
  | .ifS init cond thn els, cont => do
    let elseE ← match els with
      | none => pure (doE .unit)
      | some s => stmt none s none
    let ife : Out.Expr :=
      .ite (← implicitConversion cond.ty (some (.basic .bool)) (← tr .val cond))
        (← stmts none thn none) elseE
    let ife ← match init with
      | none => pure ife
      | some s => stmt none s (some ife)
    pure (seqE ife cont)
  | .forS init cond post body, cont => do
    let c ← read
    let mut condE ← match cond with
      | none => pure (.lit (.bool true))
      | some x => tr .val x
    let mut postE ← match post with
      | none => pure .unit
      | some s => stmt none s none
    let mut bodyE ← stmts none body none
    if let some l := label then bodyE := Out.catchLabel l bodyE
    -- each iteration has its own copy of each variable x the init statement declares, which
    -- matters only if the loop captures x or takes its address: then the cell `$iter_x`
    -- holds the address of the current iteration's copy
    let cells : List (String × Ty) := match init with
      | some (.define lhs _) => lhs.filterMap fun
        | .ident n (.localVar true id) i =>
          if n != "_" && loopVarEscapes c id cond post body then some (n, i.ty) else none
        | _ => none
      | _ => []
    for (x, _) in cells do perIterationLoopVar x
    for (x, t) in cells.reverse do
      let tg ← glangType t
      let ptrT ← glangType (.pointer t)
      let cell : Out.Expr := .var ("$iter_" ++ x)
      let ld := load ptrT cell
      condE := let1 x ld condE
      bodyE := let1 x ld bodyE
      postE := let1 x (instrApp (.alloc tg) (load tg ld)) (doSeq (store ptrT cell (.var x)) (some postE))
    let mut e := Out.forLoop condE bodyE postE
    for (x, t) in cells.reverse do
      e := let1 ("$iter_" ++ x) (instrApp (.alloc (← glangType (.pointer t))) (.var x)) e
    let e' ← match init with
      | none => pure e
      | some s => stmt none s (some e)
    pure (seqE e' cont)
  | .range key value define x body, cont => do
    if let some m ← ModelCheck.range value define x then unsupported m
    let c ← read
    -- recover() in the body of a range over a function returns nil in Go
    let isFunc := match underlyingIn c x.ty with
      | .ok (.func _ _ _) => true
      | _ => false
    let mut bodyE ← withReader (fun c => if isFunc then { c with recoverCell := "" } else c)
      (stmts none body none)
    if let some l := label then bodyE := Out.catchLabel l bodyE
    let (keyT, valueT) ← rangeIterTypes x.ty
    let (bodyK, sharedK) ← rangeVar define "$key" keyT body bodyE key
    let (bodyV, sharedV) ← rangeVar define "$value" valueT body bodyK value
    let xE ← tr .val x
    let (loopE, evalRange) ← rangeLoop x xE value.isSome bodyV
    let mut e := loopE
    for (n, t) in [sharedK, sharedV].filterMap id do
      e := let1 n (allocZero (← glangType t)) e
    if evalRange then e := let1 "$range" xE e
    pure (seqE e cont)
  | .labeled l s, cont =>
    let labeled := stmt (some l) s cont
    let plain := stmt none s none
    match s with
    | .forS _ _ _ _ | .range _ _ _ _ _ => labeled
    | .switch _ _ _ | .typeSwitch _ _ _ _ | .select _ => do
      pure (seqE (Out.catchBreak (Out.catchLabel l (← plain))) cont)
    | _ => unsupported "label on a statement other than for, range, switch or select"
  | .block ss, cont => stmts none ss cont
  | .assign lhs rhs, cont => do
    if let some m ← ModelCheck.assign lhs rhs then unsupported m
    let pieces ← lhsPieces (lhs.length > 1) lhs
    let (vals, destr) ← rhsTrans (rhs.length != lhs.length) rhs
    assignCore lhs pieces (rhs.map (·.ty)) vals destr false cont
  | .define lhs rhs, cont => do
    -- the new variables are not in scope in the right-hand sides
    let pieces ← lhsPieces (lhs.length > 1) lhs
    let (vals, destr) ← rhsTrans (rhs.length != lhs.length) rhs
    assignCore lhs pieces (rhs.map (·.ty)) vals destr true cont
  | .varSpec names values, cont => do
    let pieces ← lhsPieces (names.length > 1) names
    let (vals, destr) ← rhsTrans (values.length != names.length) values
    assignCore names pieces (values.map (·.ty)) vals destr true cont
  | .varDecl specs, cont => varSpecs specs cont
  | .constDecl names, cont => match cont with
    -- `functionConstSpec`: a Lean `let` of each constant (whose uses goose writes by name,
    -- `Out.Val.constRef`), the last one innermost
    | some k => names.reverse.foldlM (fun k n => match n with
        | .ident "_" _ _ => pure k
        | .ident x _ i => do
          match ← constantLiteral i.ty (i.val.getD (.unsupported "no value")) i.bits with
          | .val v => pure (Out.Expr.termLet x v k)
          | _ => nope "a constant that is not a value"
        | _ => nope "a constant declaration of a name that is not an identifier") k
    | none => nope "a constant declaration ending a block"
  | .typeDecl, cont => pure (cont.getD (doE .unit))
  | .assignOp op lhs rhs xy yx, cont => do
    let r ← binExprCore op lhs.ty rhs.ty xy yx (tr .val lhs) (tr .val rhs) default
    pure ((← lhsPiece false lhs).assign 0 r cont)
  | .incDec x inc, cont => do
    let t ← glangType x.ty
    let y ← match ← underlying x.ty with
      | .basic k => match one k with
        | some l => pure (Out.Expr.lit l)
        | none => unsupported "inc or dec statement with unsupported type"
      | _ => unsupported "inc or dec statement with unsupported type"
    let o : Out.Op := if inc then .plus else .sub
    pure ((← lhsPiece false x).assign 0 (Out.goOp o t (← tr .val x) y) cont)
  | .brk, cont => pure (seqE (.app (.prim .doBreak) .unit) cont)
  | .cont, cont => pure (seqE (.app (.prim .doContinue) .unit) cont)
  | .brkTo l, cont => pure (seqE (.app (.prim .doBreakTo) (.lit (.name l))) cont)
  | .contTo l, cont => pure (seqE (.app (.prim .doContinueTo) (.lit (.name l))) cont)
  | .fallthrough, _ => nope "unexpected control flow fallthrough"
  | .switch init tag clauses, cont => do
    let (tagE, tagT) ← match tag with
      | none => pure (Out.Expr.lit (.bool true), Ty.basic .bool)
      | some t => do pure (← tr .val t, t.ty)
    let cs ← swClauses tagT clauses
    let mut e : Out.Expr := doE .unit
    for (conds, b) in cs do
      if conds.isNone then e := b
    for (conds, b) in cs.reverse do
      match conds with
      | none => pure ()
      | some [] => nope "a case with no expressions"
      | some (c0 :: cs') =>
        let cond := cs'.foldl (fun acc c => Out.lor c acc) c0
        e := .ite cond b e
    e := let1 "$sw" tagE e
    let e' ← match init with
      | none => pure e
      | some s => stmt none s (some e)
    let e' := if Go.CaseClause.anyList skipFuncLit breakVisit clauses then Out.catchBreak e' else e'
    pure (seqE e' cont)
  | .typeSwitch init bind y clauses, cont => do
    let yT ← glangType y.ty
    let cs ← tsClauses clauses
    let alloc (t : Out.GoType) (src : String) (b : Out.Expr) : Out.Expr := match bind with
      | some x => let1 x (instrApp (.alloc t) (.var src)) b
      | none => b
    let isNil (t : Ty) : Bool := identical t (.basic .untypedNil)
    let mut e : Out.Expr := doE .unit
    match cs.find? (·.1.isNone) with
    | some (_, b) => e := alloc yT "$y" b
    | none => pure ()
    for (tys, b) in cs.reverse do
      let some tys := tys | continue
      let body ← match tys with
        | [t] => if isNil t then pure (alloc yT "$x" b) else do pure (alloc (← glangType t) "$x" b)
        | _ => pure (alloc yT "$x" b)
      e := .ite (.var "$ok") body e
      let isNilCond : Out.Expr := Out.goOp .equals yT (.var "$y") (.lit .interfaceNil)
      match tys with
      | [t] =>
        if isNil t then
          e := let1 "$x" (.var "$y") e
          e := let1 "$ok" isNilCond e
        else
          e ← liftE (letE ["$x", "$ok"] (instrApp (.typeAssert2 (← glangType t)) (.var "$y")) (some e))
      | t0 :: ts =>
        e := let1 "$x" (.var "$y") e
        let getCond (t : Ty) : M Out.Expr :=
          if isNil t then pure isNilCond
          else do pure (.snd (instrApp (.typeAssert2 (← glangType t)) (.var "$y")))
        let mut cond ← getCond t0
        for t in ts do
          cond := Out.lor (← getCond t) cond
        e := let1 "$ok" cond e
      | [] => nope "a case with no types"
    e := let1 "$y" (← tr .val y) e
    let e' ← match init with
      | none => pure e
      | some s => stmt none s (some e)
    let e' := if Go.CaseClause.anyList skipFuncLit breakVisit clauses then Out.catchBreak e' else e'
    pure (seqE e' cont)
  | .go call, cont => do
    match call with
    | .call fn args ell _ => do
      let e := let1 "$go" (← tr .val fn) (doSeq (.fork (Out.call (.var "$go") (← callArgs fn.ty))) cont)
      callPrelude fn.ty (← exprList args) ell (firstParamTy fn ell) e
    | _ => nope "go of a non-call"
  | .dfr call, cont => do
    match call with
    | .call fn args ell _ => do
      let c ← read
      let argsT ← exprList args
      let fpt := firstParamTy fn ell
      let vfn := tr .val fn
      match fn with
      | .funcLit _ _ _ _ =>
        deferCore fn.ty (← withReader (fun c => { c with funcLitDeferred := true }) vfn)
          argsT ell fpt false cont
      | .ident n (.func p targs) _ =>
        if (recoveringCallee c.pkg fn).isSome then
          deferCore fn.ty (Out.funcResolve (p ++ "." ++ n ++ "'deferred") (← glangTypes targs))
            argsT ell fpt true cont
        else deferCore fn.ty (← vfn) argsT ell fpt false cont
      | .fieldSel x sel s _ =>
        if (recoveringCallee c.pkg fn).isSome then
          deferCore fn.ty (← methodValCore x s (sel ++ "'deferred") (tr .addr x) (tr .val x))
            argsT ell fpt true cont
        else deferCore fn.ty (← vfn) argsT ell fpt false cont
      | _ =>
        if (recoveringCallee c.pkg fn).isSome then
          unsupported "a parenthesized deferred function that calls recover()"
        deferCore fn.ty (← vfn) argsT ell fpt false cont
    | _ => nope "defer of a non-call"
  | .send ch v, cont => do
    let et ← chanElem ch.ty
    let e := Out.apps (.prim (.chanSend (← glangType et))) [.var "$chan", .var "$v"]
    let e := let1 "$v" (← implicitConversion v.ty (some et) (← tr .val v)) e
    let e := let1 "$chan" (← tr .val ch) e
    pure (doSeq e cont)
  | .select clauses, cont => do
    let cs ← selClauses clauses
    let dflt := cs.findSome? fun
      | .dflt b => some b
      | _ => none
    let mut commCls : List Out.CommClause := []
    let mut chs : List Out.Expr := []
    for i in List.range cs.length do
      match cs[i]? with
      | some (.send t ch _ b) =>
        commCls := commCls ++ [.mk (.send t (.var ("$ch" ++ natStr i)) (.var ("$v" ++ natStr i))) b]
        chs := chs ++ [ch]
      | some (.recv t ch b) =>
        commCls := commCls ++ [.mk (.recv t (.var ("$ch" ++ natStr i))) b]
        chs := chs ++ [ch]
      | _ => pure ()
    let mut e : Out.Expr := .app (.instr .selectStmt) (.selectClauses dflt commCls)
    -- Go evaluates each case's channel, then its send value, in source order (goose indexes
    -- the clauses, default included, by the channels' positions)
    for j in (List.range chs.length).reverse do
      if let some (.send _ _ v _) := cs[j]? then
        e := let1 ("$v" ++ natStr j) v e
      e := let1 ("$ch" ++ natStr j) (chs.getD j default) e
    let e' := if Go.CommClause.anyList skipFuncLit breakVisit clauses then Out.catchBreak e else e
    pure (seqE e' cont)
  | .unsupported w, _ => unsupported w
termination_by structural x _ => x

/-- `stmtList`: the statements `ss`, then `cont`. -/
def stmts (label : Option String) : List Go.Stmt → Option Out.Expr → M Out.Expr
  | [], none => pure (doE .unit)
  | [], some k => pure k
  | s :: ss, cont => do
    -- every statement but the last is followed by the rest; the last by nothing, and the
    -- whole list by `cont`
    let e ← stmt label s (← stmtsSeq ss)
    pure (seqE e cont)
termination_by structural x => x

/-- The statements `ss` with nothing after them, `none` if there are none. -/
def stmtsSeq : List Go.Stmt → M (Option Out.Expr)
  | [] => pure none
  | s :: ss => do pure (some (← stmt none s (← stmtsSeq ss)))
termination_by structural x => x

/-- `stmtsSeq` of a switch clause's body, without a final `fallthrough` (and whether there is
one). -/
def stmtsSeqFT : List Go.Stmt → M (Option Out.Expr × Bool)
  | [] => pure (none, false)
  | [.fallthrough] => pure (none, true)
  | s :: ss => do
    let (r, ft) ← stmtsSeqFT ss
    pure (some (← stmt none s r), ft)
termination_by structural x => x

/-- `varDeclStmt` of `var`: each spec wraps the ones before it (as goose does). -/
def varSpecs : List Go.Stmt → Option Out.Expr → M Out.Expr
  | [], some k => pure k
  | [], none => nope "an empty var declaration ending a block"
  | s :: ss, cont => do varSpecs ss (some (← stmt none s cont))
termination_by structural x _ => x
end

/-! ## Declarations -/

/-- The Go name goose gives the declaration `d`: `T.M` for a method `M` of `T`. -/
def Go.FuncDecl.goName (d : Go.FuncDecl) : String :=
  match d.recv with
  | some r => r.typeName ++ "." ++ d.name
  | none => d.name

/-- `funcDecl` -/
def funcDecl (d : Go.FuncDecl) : M Out.Func := do
  let some bodyStmts := d.body | unsupported "external function"
  let c ← read
  let name := d.goName
  let rec_ := recovering c.pkg name
  let cell := if rec_ then "$recover" else ""
  withReader (fun c => { c with
      results := d.results, typeParams := d.typeParams, recoverCell := cell
      funcLitDeferred := false, curDecl := if d.isInit then "init" else d.goName
      file := (d.pos.splitOn ":").head! }) do
    let mut body ← stmts none bodyStmts none
    for p in d.params do
      if p.name != "_" && p.name != "" then
        body := let1 p.name (instrApp (.alloc (← glangType p.ty)) (.var p.name)) body
    if let some r := d.recv then
      if r.name != "_" && r.name != "" then
        body := let1 r.name (instrApp (.alloc (← glangType r.ty)) (.var r.name)) body
    let wrapped ← wrapFuncBody body d.results (usesDefer bodyStmts) (defersRecovering c.pkg bodyStmts)
    let params := d.params.map fun p => if p.name == "" then "_" else p.name
    let names := (match d.recv with
        | some r => [if r.name == "" then "_" else r.name]
        | none => []) ++
      (if rec_ then ["$recover"] else []) ++ (if params.isEmpty then ["_"] else params)
    pure { name := if rec_ then name ++ "'deferred" else name
           typeParams := d.typeParams.map (·.name)
           impl := Out.vLam names wrapped }

/-- The translation of a package: each function Lean goose translates, and, for each one it
does not, its name and why. -/
structure Result where
  pkg : Out.Package
  failures : List (String × String)

/-- Lean goose. So far it translates the functions and methods of a package (no types,
constants, variables or initialization). -/
def translate (pkg : Go.Package) : Result := Id.run do
  let ctx : Ctx := { pkg }
  let mut funcs := []
  let mut failures := []
  for d in pkg.decls do
    match d with
    | .func f =>
      match ((funcDecl f).run ctx).run' {} with
      | .ok o => funcs := funcs ++ [o]
      | .error e => failures := failures ++ [(f.goName, e)]
    | .unsupported w _ => failures := failures ++ [("", w)]
    | _ => pure ()
  pure { pkg := { path := pkg.path, funcs }, failures }

/-- Lean goose's translation of the function or method `name` (`T.M`) of `pkg` alone. -/
def translateFunc (pkg : Go.Package) (name : String) : Except String Out.Func :=
  match pkg.decls.find? (fun
      | .func f => f.goName == name || f.goName ++ "'deferred" == name
      | _ => false) with
  | some (.func f) => ((funcDecl f).run { pkg }).run' {}
  | _ => throw s!"no function {name}"

/-- Lean goose on a whole package: its translation, or why some declaration is not
translated. -/
def translatePackage (pkg : Go.Package) : Except String Out.Package := do
  let r := translate pkg
  match r.failures with
  | [] => pure { r.pkg with
      name := pkg.name
      imports := pkg.imports.map fun i => { path := i.path, name := i.name } }
  | (n, e) :: _ => throw s!"{n}: {e}"

end Perennial.Goose
