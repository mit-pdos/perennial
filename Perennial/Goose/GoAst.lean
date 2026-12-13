/-
The typed Go syntax that goose translates.

A `Go.Package` is a Go package as the Go front end sees it after type checking:
the syntax of `go/ast`, with what `go/types` records about it attached to each
node (an expression's type, its mode and its constant value; an identifier's
object; a define statement's new variables). Lean goose (`Perennial/Goose/Translate.lean`)
is a function of a `Go.Package` alone, so that what goose does is a Lean
definition one can state theorems about.

A `Go.Package` is produced from Go source by the exporter `goose/cmd/goose-ast`,
which runs the same loader as goose (`util.LoadPackages`: build tags, overlays,
model overlays) and prints the result as a Lean term. The exporter makes no
translation decisions: it copies the parser's syntax and the type checker's
facts. Nodes it does not export yet are `unsupported`, which Lean goose rejects.

Conventions:
* An alias is `alias pkg name args target`, as the source writes it (goose writes the alias
  by name); type identity (`Ty.unalias`, `Types.Identical`) looks through it. `byte` and
  `rune` are aliases of `uint8` and `int32`.
* A named type is `named pkg name args`; its underlying type is in the
  package's `typeDecls`, which cover every named type the package mentions, of
  its own package or another (the underlying type of a generic one is written
  in terms of its type parameters, `typeParam name i`).
* Strings of the Go program (constants) are byte lists: Go strings need not be UTF-8.
  Identifiers and package paths are Lean `String`s.
-/
module

@[expose] public section

set_option autoImplicit false

namespace Perennial.Goose.Go

/-- The kinds of `go/types` basic types (`types.BasicKind`), with `byte` = `uint8` and
`rune` = `int32`. -/
inductive BasicKind where
  | bool | int | int8 | int16 | int32 | int64
  | uint | uint8 | uint16 | uint32 | uint64 | uintptr
  | float32 | float64 | complex64 | complex128 | string | unsafePointer
  | untypedBool | untypedInt | untypedRune | untypedFloat | untypedComplex | untypedString
  | untypedNil
deriving DecidableEq, Repr, Inhabited

inductive ChanDir where
  | sendRecv | sendOnly | recvOnly
deriving DecidableEq, Repr, Inhabited

mutual
/-- A `go/types` type (`types.Type`), unaliased. -/
inductive Ty where
  | basic (k : BasicKind)
  /-- A defined (or predeclared non-basic: `error`, `comparable`, with `pkg = ""`) type. -/
  | named (pkg name : String) (args : List Ty)
  /-- The type parameter `name`, the `index`th of its list. -/
  | typeParam (name : String) (index : Nat)
  | pointer (elem : Ty)
  | slice (elem : Ty)
  | array (len : Nat) (elem : Ty)
  | map (key elem : Ty)
  | chan (dir : ChanDir) (elem : Ty)
  /-- A struct type, and how Go prints it (`types.TypeString`, packages by path): the key of
  its structure's name (`util.AnonStructName`). -/
  | struct (fields : List Field) (key : String)
  /-- A signature (without its receiver). -/
  | func (params : List Ty) (variadic : Bool) (results : List Ty)
  /-- An interface type: all its methods (those of embedded interfaces too), ordered by their
  ids (`types.Interface.Method`), and its embedded elements that are not interfaces made of
  methods only (unions, other types, constraint interfaces). -/
  | interface (methods : List Method) (embeddeds : List Ty)
    /- As declared: its explicit methods' signatures, and every type it embeds (interfaces of
    methods only too). Type identity ignores them. -/
    (explicit : List Ty) (embedAll : List Ty)
  /-- A union `t₁ | ~t₂ | ...`, an element of a constraint interface. -/
  | union (terms : List Term)
  /-- The type of a call with several results. -/
  | tuple (ts : List Ty)
  /-- A type the exporter does not export yet (described). -/
  | unsupported (what : String)
  /-- An alias `pkg.name[args]` (`types.Alias`), as written, of `target` (`types.Unalias`);
  `byte` and `rune`, which `go/types` writes as named basic types, are aliases of package `""`.
  Type identity looks through it (`Ty.unalias`); goose writes it by name. -/
  | alias (pkg name : String) (args : List Ty) (target : Ty)

inductive Field where
  | mk (name : String) (ty : Ty) (embedded : Bool) (tag : String)

inductive Method where
  /-- A method `name`, of package `pkg` if it is unexported, with signature `sig` (a `func`). -/
  | mk (name : String) (pkg : String) (sig : Ty)

/-- A term of a union: `~t` if `tilde`. -/
inductive Term where
  | mk (tilde : Bool) (ty : Ty)
end

deriving instance Repr for Ty, Field, Method, Term

instance : Inhabited Ty := ⟨.basic .bool⟩

/-! Type identity (`types.Identical`) is syntactic equality, written out by structural
recursion (Lean derives no `DecidableEq` for nested inductives, and its derived `BEq` is
`partial`, which does not reduce): goose's decisions must reduce in the kernel, so that
`rfl` proves what goose outputs. -/
mutual
def Ty.beq : Ty → Ty → Bool
  | .basic a, .basic b => a == b
  | .named p n as, .named q m bs => p == q && n == m && Ty.beqs as bs
  | .typeParam n i, .typeParam m j => n == m && i == j
  | .pointer a, .pointer b => Ty.beq a b
  | .slice a, .slice b => Ty.beq a b
  | .array n a, .array m b => n == m && Ty.beq a b
  | .map k a, .map l b => Ty.beq k l && Ty.beq a b
  | .chan d a, .chan e b => d == e && Ty.beq a b
  | .struct fs _, .struct gs _ => Field.beqs fs gs
  | .func ps v rs, .func qs w ss => Ty.beqs ps qs && v == w && Ty.beqs rs ss
  | .interface ms es _ _, .interface ns fs _ _ => Method.beqs ms ns && Ty.beqs es fs
  | .union ts, .union us => Term.beqs ts us
  | .tuple as, .tuple bs => Ty.beqs as bs
  | _, _ => false
termination_by structural a => a
def Ty.beqs : List Ty → List Ty → Bool
  | [], [] => true
  | a :: as, b :: bs => Ty.beq a b && Ty.beqs as bs
  | _, _ => false
termination_by structural a => a
def Field.beqs : List Field → List Field → Bool
  | [], [] => true
  | .mk n a e t :: as, .mk m b f u :: bs =>
    n == m && Ty.beq a b && e == f && t == u && Field.beqs as bs
  | _, _ => false
termination_by structural a => a
def Method.beqs : List Method → List Method → Bool
  | [], [] => true
  | .mk n p a :: as, .mk m q b :: bs => n == m && p == q && Ty.beq a b && Method.beqs as bs
  | _, _ => false
termination_by structural a => a
def Term.beqs : List Term → List Term → Bool
  | [], [] => true
  | .mk t a :: as, .mk u b :: bs => t == u && Ty.beq a b && Term.beqs as bs
  | _, _ => false
termination_by structural a => a
end

mutual
/-- `t` with every alias replaced by the type it denotes (`types.Unalias`, deeply). -/
def Ty.unalias : Ty → Ty
  | .alias _ _ _ t => Ty.unalias t
  | .named p n as => .named p n (Ty.unaliasList as)
  | .pointer e => .pointer (Ty.unalias e)
  | .slice e => .slice (Ty.unalias e)
  | .array n e => .array n (Ty.unalias e)
  | .map k e => .map (Ty.unalias k) (Ty.unalias e)
  | .chan d e => .chan d (Ty.unalias e)
  | .struct fs k => .struct (Field.unaliasList fs) k
  | .func ps v rs => .func (Ty.unaliasList ps) v (Ty.unaliasList rs)
  | .interface ms es xs as => .interface (Method.unaliasList ms) (Ty.unaliasList es) (Ty.unaliasList xs) (Ty.unaliasList as)
  | .union ts => .union (Term.unaliasList ts)
  | .tuple ts => .tuple (Ty.unaliasList ts)
  | t@(.basic _) | t@(.typeParam _ _) | t@(.unsupported _) => t
termination_by structural t => t
def Ty.unaliasList : List Ty → List Ty
  | [] => []
  | t :: ts => Ty.unalias t :: Ty.unaliasList ts
termination_by structural t => t
def Field.unaliasList : List Field → List Field
  | [] => []
  | .mk n t e g :: fs => .mk n (Ty.unalias t) e g :: Field.unaliasList fs
termination_by structural t => t
def Method.unaliasList : List Method → List Method
  | [] => []
  | .mk n p t :: ms => .mk n p (Ty.unalias t) :: Method.unaliasList ms
termination_by structural t => t
def Term.unaliasList : List Term → List Term
  | [] => []
  | .mk b t :: ts => .mk b (Ty.unalias t) :: Term.unaliasList ts
termination_by structural t => t
end

/-- `t` without the aliases at its top (`types.Unalias`). -/
def Ty.unaliasTop : Ty → Ty
  | .alias _ _ _ t => Ty.unaliasTop t
  | t => t

/-- Type identity (`types.Identical`): syntactic equality up to aliases. -/
instance : BEq Ty := ⟨fun a b => Ty.beq a.unalias b.unalias⟩

/-- A constant value (`constant.Value`). -/
inductive ConstVal where
  | bool (b : Bool)
  | string (bytes : List Nat)
  | int (i : Int)
  /-- An exact rational `num / den`, `den > 0`, in lowest terms. -/
  | float (num : Int) (den : Nat)
  | unsupported (what : String)
deriving DecidableEq, Repr, Inhabited

/-- The mode of an expression (`types.TypeAndValue`: `IsVoid`, `IsType`, `IsBuiltin`,
`Addressable`, ...). -/
inductive Mode where
  | novalue | builtin | typexpr | constant | variable | mapindex | value | commaok
deriving DecidableEq, Repr, Inhabited

/-- What the type checker records about an expression (`types.Info.Types`). -/
structure Info where
  ty : Ty
  mode : Mode
  val : Option ConstVal := none
  /-- A constant of a floating-point type: its value at `float64` and at `float32`, as bits
  (`constant.Float64Val`, `constant.Float32Val`). -/
  bits : Option (Nat × Nat) := none
  /-- A reference to a package variable: its position, `file:line` (goose's messages). -/
  pos : String := ""
deriving Repr, Inhabited

/-- The object an identifier denotes (`types.Info.Uses`/`Defs`). -/
inductive Obj where
  /-- A variable that is not package-level (a parameter, result or local), identified by `id`
  (unique in the package). `isDef`: this identifier declares it (`types.Info.Defs`). -/
  | localVar (isDef : Bool) (id : Nat)
  /-- A package-level variable of package `pkg`. -/
  | pkgVar (pkg : String)
  /-- A package-level function of package `pkg`, with its type arguments at this use
  (`types.Info.Instances`). -/
  | func (pkg : String) (typeArgs : List Ty)
  /-- A constant of package `pkg` (`""` for `true`, `false`, `iota`), with its type and value. -/
  | const (pkg : String) (ty : Ty) (val : ConstVal)
  | typeName
  /-- A predeclared function (`len`, `append`, ...). -/
  | builtin (name : String)
  | nil
  | pkgName (path : String)
  /-- A struct field (the key of a struct literal's element). -/
  | field
  /-- The blank identifier `_` on the left of an assignment, or no object. -/
  | none
deriving Repr, Inhabited

inductive BinOp where
  | add | sub | mul | quo | rem | and | or | xor | shl | shr | andNot
  | land | lor | eql | neq | lss | gtr | leq | geq
deriving DecidableEq, Repr, Inhabited

inductive UnOp where
  /-- `-x`, `+x`, `!x`, `^x`, `<-x`, `&x` -/
  | neg | pos | not | xor | arrow | addr
deriving DecidableEq, Repr, Inhabited

inductive SelKind where
  | fieldVal | methodVal | methodExpr
deriving DecidableEq, Repr, Inhabited

/-- What `go/types` records about a field or method selector `x.sel` (`types.Selection`). -/
structure Selection where
  kind : SelKind
  /-- `Recv()`: the type of `x` -/
  recv : Ty
  /-- `Index()`: the path of field indices to the field or method (embedded fields first) -/
  index : List Nat
  /-- `Indirect()` -/
  indirect : Bool
  /-- A method: whether its receiver is a pointer -/
  ptrRecv : Bool := false
  /-- A method value whose `x` is addressable: whether the method set of `*T`, for `T` the type
  of `x`, has the method (`types.LookupFieldOrMethod`), so that `x.m` is `(&x).m` -/
  addrHasMethod : Bool := false
  /-- A method of a named type declared in the package being exported: that type's name
  (the method's origin's receiver base type), `""` otherwise -/
  localRecv : String := ""
deriving Repr, Inhabited

/-- A parameter or result: its name (`""` if unnamed, `_` if blank) and type. -/
structure Param where
  name : String
  ty : Ty
deriving Repr, Inhabited

mutual
/-- A Go expression (`ast.Expr`) with its type-checker facts. -/
inductive Expr where
  | ident (name : String) (obj : Obj) (info : Info)
  | basicLit (info : Info)
  | paren (x : Expr) (info : Info)
  | unary (op : UnOp) (x : Expr) (info : Info)
  /-- `x op y`; `xy`, `yx`: whether `x`'s type is assignable to `y`'s, and `y`'s to `x`'s
  (`types.AssignableTo`) -/
  | binary (op : BinOp) (x y : Expr) (xy yx : Bool) (info : Info)
  | call (fn : Expr) (args : List Expr) (ellipsis : Bool) (info : Info)
  /-- An expression that denotes a type (`info.mode = .typexpr`), whatever its syntax. -/
  | typeExpr (info : Info)
  | star (x : Expr) (info : Info)
  /-- `x.sel`, where `x` is an imported package's name (a qualified identifier): `obj` is
  the object `sel` denotes. -/
  | selector (x : Expr) (sel : String) (obj : Obj) (info : Info)
  /-- `x.sel`, a field or method selector. -/
  | fieldSel (x : Expr) (sel : String) (s : Selection) (info : Info)
  /-- `T{elts}` (`hasType`) or `{elts}` (the type elided); `info.ty` is the literal's type. -/
  | compositeLit (hasType : Bool) (elts : List Elt) (info : Info)
  /-- `x[i]` -/
  | index (x i : Expr) (info : Info)
  /-- `f[T₁, T₂]`, an explicit instantiation -/
  | indexList (x : Expr) (info : Info)
  /-- `x[low:high:max]` -/
  | slice (x : Expr) (low high max : Option Expr) (info : Info)
  /-- `x.(T)`, with the type `T` -/
  | typeAssert (x : Expr) (ty : Ty) (info : Info)
  /-- `func(params) results { body }` -/
  | funcLit (params : List Param) (results : List Param) (body : List Stmt) (info : Info)
  | unsupported (what : String) (info : Info)

/-- An element of a composite literal. -/
inductive Elt where
  /-- `key: value`; `key` is a field name (an identifier with `Obj.field`) or an expression. -/
  | kv (key value : Expr)
  | val (value : Expr)

/-- A clause of a switch or type switch: `case list:` (`none`: `default:`) and its body. In a
switch, `assignable` has, for each expression of `list`, whether its type is assignable to
the tag's (`bool` without a tag) and the tag's to its. -/
inductive CaseClause where
  | mk (list : Option (List Expr)) (assignable : List (Bool × Bool)) (body : List Stmt)

/-- A clause of a select statement. -/
inductive CommClause where
  | dflt (body : List Stmt)
  /-- `case ch <- v:` -/
  | send (ch v : Expr) (body : List Stmt)
  /-- `case <-ch:` (`assign = none`), `case lhs = <-ch:` (`some false`) or
  `case lhs := <-ch:` (`some true`): the receive's operand `ch` and the receive expression's
  info. -/
  | recv (ch : Expr) (recvInfo : Info) (assign : Option Bool) (lhs : List Expr) (body : List Stmt)

/-- A Go statement (`ast.Stmt`). -/
inductive Stmt where
  | expr (x : Expr)
  /-- `lhs = rhs` -/
  | assign (lhs rhs : List Expr)
  /-- `lhs := rhs`; each new variable's identifier has `Obj.localVar true`. -/
  | define (lhs rhs : List Expr)
  /-- `lhs op= rhs`; `xy`, `yx` as for a binary expression -/
  | assignOp (op : BinOp) (lhs rhs : Expr) (xy yx : Bool)
  | incDec (x : Expr) (inc : Bool)
  | ret (results : List Expr)
  | ifS (init : Option Stmt) (cond : Expr) (thn : List Stmt) (els : Option Stmt)
  | forS (init : Option Stmt) (cond : Option Expr) (post : Option Stmt) (body : List Stmt)
  /-- `for key, value := range x` (`define`) or `for key, value = range x` -/
  | range (key value : Option Expr) (define : Bool) (x : Expr) (body : List Stmt)
  | block (ss : List Stmt)
  /-- `var names = values`, one spec of a `var` declaration; `values` empty if none. -/
  | varSpec (names values : List Expr)
  /-- `var (spec; spec; ...)`, a `var` declaration of several specs, each a `varSpec`. -/
  | varDecl (specs : List Stmt)
  /-- `const (...)`: the constants' identifiers, in source order. -/
  | constDecl (names : List Expr)
  /-- `type (...)` -/
  | typeDecl
  | brk
  | cont
  | brkTo (label : String)
  | contTo (label : String)
  | fallthrough
  | labeled (label : String) (s : Stmt)
  | switch (init : Option Stmt) (tag : Option Expr) (clauses : List CaseClause)
  /-- `switch x := y.(type)` (`bind = some x`) or `switch y.(type)` -/
  | typeSwitch (init : Option Stmt) (bind : Option String) (y : Expr) (clauses : List CaseClause)
  | go (call : Expr)
  | dfr (call : Expr)
  | send (ch v : Expr)
  | select (clauses : List CommClause)
  | unsupported (what : String)
end

deriving instance Repr for Expr, Elt, CaseClause, CommClause, Stmt

instance : Inhabited Expr := ⟨.unsupported "" default⟩
instance : Inhabited Stmt := ⟨.unsupported ""⟩

def Expr.info : Expr → Info
  | .ident _ _ i | .basicLit i | .paren _ i | .unary _ _ i | .binary _ _ _ _ _ i
  | .call _ _ _ i | .typeExpr i | .star _ i | .selector _ _ _ i | .fieldSel _ _ _ i
  | .compositeLit _ _ i | .index _ _ i | .indexList _ i | .slice _ _ _ _ i | .typeAssert _ _ i
  | .funcLit _ _ _ i | .unsupported _ i => i

def Expr.ty (e : Expr) : Ty := e.info.ty

/-- A type parameter: its name and constraint (the underlying interface of its bound). -/
structure TypeParam where
  name : String
  constraint : Ty
deriving Repr, Inhabited

/-- A method of a method set (`types.Selection` of a `types.MethodSet`). -/
structure MethodSel where
  name : String
  /-- `types.Func.Id`: the name, qualified by the package path if unexported -/
  id : String
  /-- the path of field indices to the method (embedded fields first), then its index -/
  index : List Nat
  /-- its signature, without the receiver -/
  sig : Ty
  /-- its declaration's receiver is a pointer -/
  recvPtr : Bool
  /-- the name of its declaration's receiver base type -/
  recvName : String
  /-- the name (`T.M`) of the method it instantiates, if it is declared in this package -/
  origin : String
deriving Repr, Inhabited

/-- A type spec (`ast.TypeSpec`): a defined type or an alias. -/
structure TypeSpec where
  name : String
  isAlias : Bool
  /-- its type parameters' names -/
  typeParams : List String
  /-- its definition as written (`types.Info.TypeOf(spec.Type)`) -/
  defn : Ty
  /-- an alias: the type it denotes -/
  target : Ty
  /-- the defined type is an interface type -/
  isInterface : Bool
  /-- the method sets of the defined type `T` (applied to its type parameters) and of `*T`
  (`types.NewMethodSet`), by id -/
  methodSet : List MethodSel
  ptrMethodSet : List MethodSel
  pos : String
deriving Repr, Inhabited

/-- A method's receiver. -/
structure Recv where
  /-- `""` if unnamed, `_` if blank -/
  name : String
  /-- the receiver's type, `T[A..]` or `*T[A..]` -/
  ty : Ty
  /-- the name of the receiver's base type `T` -/
  typeName : String
deriving Repr, Inhabited

/-- A function or method declaration (`ast.FuncDecl`). -/
structure FuncDecl where
  name : String
  /-- the receiver of a method -/
  recv : Option Recv := none
  /-- an `init` function, whose `name` is `init.<i>` for the `i`th one (in source order) -/
  isInit : Bool := false
  /-- the type parameters: a function's, or a method's receiver type's -/
  typeParams : List TypeParam
  params : List Param
  variadic : Bool
  results : List Param
  /-- `none` for a function without a body (implemented in assembly), and for a function
  the goose config does not translate (whose body Lean goose does not read). -/
  body : Option (List Stmt)
  /-- The type declarations in its body (goose translates them as package-level types). -/
  localTypes : List TypeSpec := []
  /-- Whether the declaration has a body (in the source). -/
  hasBody : Bool := true
  /-- The text of its doc comment (`ast.CommentGroup.Text`, without the last newline). -/
  doc : String := ""
  /-- `file:line:col` of the declaration's name. -/
  pos : String
deriving Repr, Inhabited

/-- A constant of a package-level `const` spec: its name, type and value. -/
structure ConstName where
  name : String
  info : Info
deriving Repr, Inhabited

/-- A package-level `const` spec (`ast.ValueSpec`). -/
structure ConstSpec where
  names : List ConstName
  /-- The text of its line comment (`ast.ValueSpec.Comment`), `""` if none. -/
  comment : String := ""
deriving Repr, Inhabited

/-- A package variable: its name, type, and its name as a blank variable in a skip entry,
`_@file.go:L` (`declfilter.BlankName` of its position). -/
structure VarName where
  name : String
  ty : Ty
  blankName : String
deriving Repr, Inhabited

/-- A package-level `var` spec (`ast.ValueSpec`). -/
structure VarSpec where
  names : List VarName
  /-- It has initializers (`var X = e`, not `var X T`). -/
  hasValues : Bool
  /-- The spec as Go prints it, on one line, after `var ` (goose's `declSource`). -/
  source : String
  /-- Its initializers declare types (in function literals). -/
  declaresTypes : Bool := false
deriving Repr, Inhabited

inductive Decl where
  | func (d : FuncDecl)
  /-- `const (...)` -/
  | consts (specs : List ConstSpec)
  /-- `var (...)` -/
  | vars (specs : List VarSpec)
  /-- `type (...)` -/
  | types (specs : List TypeSpec)
  | unsupported (what : String) (pos : String)
deriving Repr, Inhabited

/-- A type declaration of a file of the package, anywhere in it (`util.TypeDecls`): its name,
whether it declares a defined type (not an alias), and its definition as written. -/
structure TypeDef where
  name : String
  named : Bool
  defn : Ty
  /-- declared at package level (not in a function) -/
  pkgLevel : Bool := true
  pos : String := ""
deriving Repr, Inhabited

/-- An `unsafe.Sizeof`, `Alignof` or `Offsetof` of the package's files, and the type whose layout
it asks. -/
structure LayoutQuery where
  builtin : String
  ty : Ty
  pos : String
deriving Repr, Inhabited

/-- The initialization of package variables (`types.Initializer`): `lhs = rhs`. -/
structure Initializer where
  lhs : List VarName
  rhs : Expr
deriving Repr, Inhabited

/-- The declaration of a named type: its type parameters and underlying type. -/
structure TypeDecl where
  pkg : String
  name : String
  typeParams : List String
  underlying : Ty
deriving Repr, Inhabited

/-- An imported package: its path and package name, and the path as its first import spec
writes it (a vendored package's path differs: `vendor/golang.org/x/...`). -/
structure Import where
  path : String
  name : String
  spec : String := ""
deriving Repr, Inhabited

/-- The package's goose config (`declfilter.FilterConfig`, the `<pkg>.toml` of the config
directory), which says how each declaration is translated (`Perennial/Goose/Filter.lean`). -/
structure Config where
  /-- `translate`, its patterns (`"*"` if empty) -/
  translate : List String := ["*"]
  /-- `imports` (`"*"` if empty) -/
  imports : List String := ["*"]
  trusted : List String := []
  /-- The skipped package variables (`[[skip]]`), with their reasons. -/
  skip : List (String × String) := []
  /-- The skip entries as written: each one's names and reason. -/
  skipEntries : List (List String × String) := []
  /-- The type names `translate_types` adds to the translated ones (`util.ExtendFilter`):
  computed by Lean goose (`extendedNames`), not exported. -/
  extraTranslated : List String := []
  /-- `[bootstrap]`: its prelude modules, if enabled. -/
  bootstrap : Option (List String) := none
  /-- `translate_types`: translate the axiomatized defined types goose can translate -/
  translateTypes : Bool := false
  /-- `translate_types_except_structs` -/
  translateTypesExceptStructs : Bool := false
deriving Repr, Inhabited

/-- A type-checked Go package. -/
structure Package where
  path : String
  name : String
  /-- The imported packages, in the order of their first import declaration (file by file). -/
  imports : List Import
  decls : List Decl
  typeDecls : List TypeDecl
  config : Config := {}
  /-- The package variables' initializers, in initialization order (`types.Info.InitOrder`). -/
  initOrder : List Initializer := []
  /-- Every type declaration of its files (`util.TypeDecls`), for `translate_types`. -/
  allTypes : List TypeDef := []
  /-- Its `unsafe.Sizeof`, `Alignof` and `Offsetof`s. -/
  layoutQueries : List LayoutQuery := []
  /-- The named types (`path.Name`) of those it mentions whose layout a Go model changes
  (`util.Models.LayoutModelled`, computed from gc's layouts). -/
  layoutModelled : List String := []
  /-- The skipped variables of the packages it imports (their goose configs), by package. -/
  depSkips : List (String × List (String × String)) := []
  /-- The files whose Go language version (`types.Info.FileVersions`) is before go1.22, where a
  loop's iterations share its variables, with that version, by base name. -/
  sharedLoopVars : List (String × String) := []
  /-- goose's `-lean-root PKG=ROOT` mappings (`glang.LeanRoots`). -/
  leanRoots : List (String × String) := []
deriving Repr, Inhabited

end Perennial.Goose.Go
