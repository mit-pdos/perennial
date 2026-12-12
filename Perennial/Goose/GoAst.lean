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
* Types are `types.Unalias`ed, so an alias is the type it denotes; `byte` and
  `rune` are `uint8` and `int32`, as in `go/types` (`Types.Identical`).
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
  | struct (fields : List Field)
  /-- A signature (without its receiver). -/
  | func (params : List Ty) (variadic : Bool) (results : List Ty)
  /-- An interface type: its explicit methods and embedded elements, as `go/types`
  reports them (`ExplicitMethod`, `EmbeddedType`). -/
  | interface (methods : List Method) (embeddeds : List Ty)
  /-- The type of a call with several results. -/
  | tuple (ts : List Ty)
  /-- A type the exporter does not export yet (described). -/
  | unsupported (what : String)

inductive Field where
  | mk (name : String) (ty : Ty) (embedded : Bool) (tag : String)

inductive Method where
  /-- A method `name`, of package `pkg` if it is unexported, with signature `sig` (a `func`). -/
  | mk (name : String) (pkg : String) (sig : Ty)
end

deriving instance Repr for Ty, Field, Method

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
  | .struct fs, .struct gs => Field.beqs fs gs
  | .func ps v rs, .func qs w ss => Ty.beqs ps qs && v == w && Ty.beqs rs ss
  | .interface ms es, .interface ns fs => Method.beqs ms ns && Ty.beqs es fs
  | .tuple as, .tuple bs => Ty.beqs as bs
  | _, _ => false
termination_by structural a => a
def Ty.beqs : List Ty → List Ty → Bool
  | [], [] => true
  | a :: as, b :: bs => Ty.beq a b && Ty.beqs as bs
  | _, _ => false
def Field.beqs : List Field → List Field → Bool
  | [], [] => true
  | .mk n a e t :: as, .mk m b f u :: bs =>
    n == m && Ty.beq a b && e == f && t == u && Field.beqs as bs
  | _, _ => false
def Method.beqs : List Method → List Method → Bool
  | [], [] => true
  | .mk n p a :: as, .mk m q b :: bs => n == m && p == q && Ty.beq a b && Method.beqs as bs
  | _, _ => false
end

instance : BEq Ty := ⟨Ty.beq⟩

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
deriving Repr, Inhabited

/-- The object an identifier denotes (`types.Info.Uses`/`Defs`). -/
inductive Obj where
  /-- A variable that is not package-level (a parameter, result or local). `isDef`: this
  identifier declares it (`types.Info.Defs`). -/
  | localVar (isDef : Bool)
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

mutual
/-- A Go expression (`ast.Expr`) with its type-checker facts. -/
inductive Expr where
  | ident (name : String) (obj : Obj) (info : Info)
  | basicLit (info : Info)
  | paren (x : Expr) (info : Info)
  | unary (op : UnOp) (x : Expr) (info : Info)
  | binary (op : BinOp) (x y : Expr) (info : Info)
  | call (fn : Expr) (args : List Expr) (ellipsis : Bool) (info : Info)
  /-- An expression that denotes a type (`info.mode = .typexpr`), whatever its syntax. -/
  | typeExpr (info : Info)
  | star (x : Expr) (info : Info)
  /-- `x.sel`, where `x` is an imported package's name (a qualified identifier): `obj` is
  the object `sel` denotes. (Field and method selectors are not exported yet.) -/
  | selector (x : Expr) (sel : String) (obj : Obj) (info : Info)
  | unsupported (what : String) (info : Info)

/-- A Go statement (`ast.Stmt`). -/
inductive Stmt where
  | expr (x : Expr)
  /-- `lhs = rhs` -/
  | assign (lhs rhs : List Expr)
  /-- `lhs := rhs`; each new variable's identifier has `Obj.localVar true`. -/
  | define (lhs rhs : List Expr)
  /-- `lhs op= rhs` -/
  | assignOp (op : BinOp) (lhs rhs : Expr)
  | incDec (x : Expr) (inc : Bool)
  | ret (results : List Expr)
  | ifS (init : Option Stmt) (cond : Expr) (thn : List Stmt) (els : Option Stmt)
  | forS (init : Option Stmt) (cond : Option Expr) (post : Option Stmt) (body : List Stmt)
  | block (ss : List Stmt)
  /-- `var names = values`, one spec of a `var` declaration; `values` empty if none. -/
  | varSpec (names values : List Expr)
  /-- `var (spec; spec; ...)`, a `var` declaration of several specs, each a `varSpec`. -/
  | varDecl (specs : List Stmt)
  | brk
  | cont
  | unsupported (what : String)
end

deriving instance Repr for Expr, Stmt

instance : Inhabited Expr := ⟨.unsupported "" default⟩
instance : Inhabited Stmt := ⟨.unsupported ""⟩

def Expr.info : Expr → Info
  | .ident _ _ i | .basicLit i | .paren _ i | .unary _ _ i | .binary _ _ _ i
  | .call _ _ _ i | .typeExpr i | .star _ i | .selector _ _ _ i | .unsupported _ i => i

def Expr.ty (e : Expr) : Ty := e.info.ty

/-- A parameter or result: its name (`""` if unnamed, `_` if blank) and type. -/
structure Param where
  name : String
  ty : Ty
deriving Repr, Inhabited

/-- A function declaration (`ast.FuncDecl`) without a receiver. -/
structure FuncDecl where
  name : String
  typeParams : List String
  params : List Param
  variadic : Bool
  results : List Param
  /-- `none` for a function without a body (implemented in assembly). -/
  body : Option (List Stmt)
  /-- `file:line:col` of the declaration's name. -/
  pos : String
deriving Repr, Inhabited

inductive Decl where
  | func (d : FuncDecl)
  | unsupported (what : String) (pos : String)
deriving Repr, Inhabited

/-- The declaration of a named type: its type parameters and underlying type. -/
structure TypeDecl where
  pkg : String
  name : String
  typeParams : List String
  underlying : Ty
deriving Repr, Inhabited

/-- An imported package: its path and package name. -/
structure Import where
  path : String
  name : String
deriving Repr, Inhabited

/-- A type-checked Go package. -/
structure Package where
  path : String
  name : String
  /-- The imported packages, in the order of their first import declaration (file by file). -/
  imports : List Import
  decls : List Decl
  typeDecls : List TypeDecl
deriving Repr, Inhabited

end Perennial.Goose.Go
