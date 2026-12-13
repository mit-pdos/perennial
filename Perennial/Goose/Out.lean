/-
What Lean goose outputs: the translation of a Go package as one Lean value.

An `Out.Package` is plain data (no Lean declarations, no references to other
packages' Lean names): GooseLang syntax (`Out.Expr`, `Out.Val`) whose Go types
(`Out.GoType`) may mention the declaration's type parameters by position
(`tparam i`), and whose references to the framework's definitions (`exceptionDo`,
`doFor`, ...) are constructors of `Out.Prim`. Its meaning is given by
`Perennial/Goose/Denote.lean`: `Out.Val.denote tys v : val` substitutes the type
arguments `tys` and maps each constructor to the GooseLang constructor or the
framework definition it names, so that the denotation of a function's `impl` is
the `val` that the `.impl` definition of the generated `.lean` file spells out.

Keeping the output as data, rather than as Lean declarations, is what lets goose
be a Lean function (`Perennial.Goose.translate : Go.Package → Except String Out.Package`)
whose results can be compared, computed with, and reasoned about. The IR depends on
nothing from the framework, so the translator can be evaluated without it.
-/
module

@[expose] public section

set_option autoImplicit false

namespace Perennial.Goose.Out

inductive ChanDir where
  | sendrecv | sendonly | recvonly

mutual
/-- `go.GoType`, with type parameters by position. Names are Lean `String`s, denoting
their UTF-8 bytes. -/
inductive GoType where
  /-- A named type: a defined type `"<pkg path>.<Name>"`, or a predeclared one (`"uint64"`). -/
  | named (name : String) (args : List GoType)
  /-- The `i`th type parameter of the declaration. -/
  | tparam (i : Nat)
  | array (n : Int) (elem : GoType)
  | struct (fields : List FieldDecl)
  | pointer (elem : GoType)
  | func (sig : Signature)
  | interface (elems : List InterfaceElem)
  | slice (elem : GoType)
  | map (key elem : GoType)
  | chan (dir : ChanDir) (elem : GoType)
  /-- `t`, which goose writes as the name `name`, an abbreviation of it (`go.untypedBool`
  for `go.bool`): it denotes `t`, and keeps goose's spelling for printing. -/
  | alias (name : String) (t : GoType)
  /-- The alias `"<pkg path>.<Name>"` applied to `args`, of `t`: it denotes `t`, and goose
  writes it by name (its descriptor `A.ty`, which the generated code defines to be `t`). -/
  | aliasNamed (name : String) (args : List GoType) (t : GoType)
  /-- The unnamed struct type `t` (with fields), which goose writes as its structure's
  `<name>.underlying` applied to the type parameters it mentions: it denotes `t`. -/
  | anonStruct (name : String) (params : List GoType) (t : GoType)
  /-- `named name args`, which goose writes as what the descriptor of the named type is defined
  to be, `go.GoType.Named "<name>" [args]` (a type of a package the translation does not
  import). -/
  | namedLit (name : String) (args : List GoType)

inductive FieldDecl where
  | field (name : String) (type : GoType) (tag : String)
  | embedded (name : String) (type : GoType) (tag : String)

inductive Signature where
  | mk (params : List GoType) (variadic : Bool) (results : List GoType)

inductive InterfaceElem where
  | method (name : String) (sig : Signature)
  | typeElem (terms : List TypeTerm)

inductive TypeTerm where
  | term (t : GoType)
  | underlying (t : GoType)
end

/-- Predeclared types, as `Perennial/Golang/Defn/Predeclared.lean` defines them. -/
abbrev GoType.basic (name : String) : GoType := .named name []

inductive Binder where
  | anon
  | named (s : String)

/-- `GoOperator` -/
inductive Op where
  | equals | lt | le | gt | ge | plus | sub | mul | div | remainder
  | and | or | xor | bitClear | shiftl | shiftr

/-- `GoUnaryOperator` -/
inductive UnOp where
  | pos | neg | not | complement

/-- The Go values that goose writes as literals, `#x` for an `x` of a Lean type. -/
inductive Lit where
  /-- `#()` -/
  | unit
  | bool (b : Bool)
  /-- `#(W64 z)`, ... -/
  | w64 (z : Int) | w32 (z : Int) | w16 (z : Int) | w8 (z : Int)
  /-- `#(z : Int)`, an untyped integer constant -/
  | int (z : Int)
  /-- `#s`, a `GoString` of the bytes `bytes` -/
  | str (bytes : List Nat)
  /-- `#(mkRat num den)`, an untyped floating-point constant -/
  | rat (num : Int) (den : Nat)
  /-- `#(go!"s")`, a `GoString` of the UTF-8 bytes of `s` (a label) -/
  | name (s : String)
  /-- `#slice.nil` -/
  | sliceNil
  /-- `#interface.nil` -/
  | interfaceNil

/-- The `GoInstruction`s goose emits, with `Out.GoType`s. -/
inductive Instr where
  | goOp (o : Op) (t : GoType)
  | goUnOp (o : UnOp) (t : GoType)
  | convert (from_ to : GoType)
  | load (t : GoType)
  | store (t : GoType)
  | alloc (t : GoType)
  | zeroVal (t : GoType)
  /-- `FuncResolve f targs`: `f` is the function's full name, `"<pkg path>.<name>"`, or a
  predeclared function's (`"len"`). -/
  | funcResolve (f : String) (targs : List GoType)
  /-- `MethodResolve t m` -/
  | methodResolve (t : GoType) (m : String)
  /-- `GlobalVarAddr x`: `x` is the variable's full name, `"<pkg path>.<name>"`. -/
  | globalVarAddr (x : String)
  | structFieldRef (t : GoType) (f : String)
  | structFieldGet (t : GoType) (f : String)
  | index (t : GoType)
  | indexRef (t : GoType)
  | slice (t : GoType)
  | fullSlice (t : GoType)
  | typeAssert (t : GoType)
  | typeAssert2 (t : GoType)
  | compositeLiteral (t : GoType)
  | selectStmt

/-- The framework's definitions that goose refers to. -/
inductive Prim where
  | exceptionDo | exceptionSeq | doExecute | doReturn
  | doFor | doBreak | doContinue
  /-- `go.shiftCount t` -/
  | shiftCount (t : GoType)
  | wrapDefer | wrapDeferRecover | recoverPanic
  | catchBreak | catchLabel | doBreakTo | doContinueTo
  | sliceForRange (t : GoType)
  | arrayForRange (n : Int) (t : GoType)
  | arrayForRangePtr (n : Int) (t : GoType)
  | arrayForRangeIndex (n : Int)
  | stringForRange
  | chanForRange (t : GoType)
  | funcForRange (arity : Nat)
  | mapForRange (k v : GoType)
  | chanReceive (t : GoType)
  | chanSend (t : GoType)
  | mapLookup1 (k v : GoType)
  | mapLookup2 (k v : GoType)
  | mapInsert (k : GoType)
  /-- `go.GlobalAlloc x t`: `x` is the variable's full name, `"<pkg path>.<name>"`. -/
  | globalAlloc (x : String) (t : GoType)
  /-- `package.init pkg_id.<path>` -/
  | packageInit (path : String)

mutual
/-- GooseLang `Expr` (`recE` is `Rec`). -/
inductive Expr where
  | val (v : Val)
  | var (x : String)
  | recE (f x : Binder) (e : Expr)
  | app (e1 e2 : Expr)
  | ite (c e1 e2 : Expr)
  | pair (e1 e2 : Expr)
  | fst (e : Expr)
  | snd (e : Expr)
  | fork (e : Expr)
  /-- `LiteralValue l`, the operand of `CompositeLiteral` -/
  | litValue (l : List KeyedElement)
  /-- `SelectStmtClauses default clauses`, the operand of `SelectStmt` -/
  | selectClauses (dflt : Option Expr) (clauses : List CommClause)
  /-- `Let x e1 e2` (`LetExpr`; `Seq e1 e2` if `x` is anonymous), which is `App (Lam x e2) e1`:
  goose writes a `let` so, and the application of a function literal as `App`. -/
  | let_ (x : Binder) (e1 e2 : Expr)
  /-- `(let x := v; e)`, a Lean `let` of a function's constant `x` (`TermLetExpr`), whose uses
  in `e` goose writes as its value: it denotes `e`. -/
  | termLet (x : String) (v : Val) (e : Expr)

/-- `keyed_element` -/
inductive KeyedElement where
  | mk (k : Option Key) (v : Element)

/-- `key` -/
inductive Key where
  | field (f : String)
  | integer (i : Int)
  | expression (t : GoType) (e : Expr)
  | litValue (l : List KeyedElement)

/-- `Element` -/
inductive Element where
  | expression (t : GoType) (e : Expr)
  | litValue (l : List KeyedElement)

/-- `comm_clause` -/
inductive CommClause where
  | mk (c : CommCase) (body : Expr)

/-- `CommCase` -/
inductive CommCase where
  | send (t : GoType) (ch e : Expr)
  | recv (t : GoType) (ch : Expr)

/-- GooseLang `val`. -/
inductive Val where
  | lit (l : Lit)
  | instr (i : Instr)
  | prim (p : Prim)
  | recV (f x : Binder) (e : Expr)
  | untypedNil
  /-- A declaration of the generated code other than a function's name, by goose's name for
  it (`X'init`, `_root_.Perennial.<pkg>.initialize'`): only in a package's `initialize'`. -/
  | global (name : String)
  /-- The constant `name` of the package or the function (`termIdent`), whose value is `v`: it
  denotes `v`, and goose writes it by name. -/
  | constRef (name : String) (v : Val)
end

instance : Inhabited Expr := ⟨.val (.lit .unit)⟩
instance : Inhabited Val := ⟨.lit .unit⟩
instance : Inhabited GoType := ⟨.basic "bool"⟩

/-! The derived forms of `Perennial/GooseLang/Lang.lean`, which denote the same terms. -/

abbrev Expr.lam (x : Binder) (e : Expr) : Expr := .recE .anon x e
abbrev Expr.seq (e1 e2 : Expr) : Expr := .let_ .anon e1 e2
abbrev Val.lamV (x : Binder) (e : Expr) : Val := .recV .anon x e

abbrev Expr.lit (l : Lit) : Expr := .val (.lit l)
abbrev Expr.instr (i : Instr) : Expr := .val (.instr i)
abbrev Expr.prim (p : Prim) : Expr := .val (.prim p)
abbrev Expr.unit : Expr := .lit .unit

/-- A translated function or method. -/
structure Func where
  /-- The Go name, `f`, `T.M` for a method `M` of `T`, or `init.<i>` for the `i`th `init`
  function (with `'deferred` appended for the variant a recovering function is translated
  as). -/
  name : String
  /-- The names of its type parameters, which its `impl` refers to by position (`tparam i`). -/
  typeParams : List String
  impl : Val

/-- An imported package: its path, and its Go package name. -/
structure Import where
  path : String
  name : String
  /-- the path as the import spec writes it (`ImportDecl`'s) -/
  spec : String := ""

/-- A declaration of the generated file (goose's `glang.Decl`), as it prints it
(`Perennial/Goose/File.lean`). -/
inductive Decl where
  /-- `ConstDecl` of a `GoString`: the name of a function or package variable. -/
  | goString (comment name value : String)
  /-- `ConstDecl` of a `val`: a package constant. -/
  | constVal (comment name : String) (v : Val)
  /-- `FuncDecl`: `<name>` (`F.impl`, `T.M.impl`, `initialize'`), its type parameters' names
  (`T#tp`), and its value. -/
  | func (comment name : String) (typeParams : List String) (impl : Val)
  /-- `AxiomDecl`: `opaque <name> ... : <ty>` -/
  | axiom_ (name ty : String)
  /-- A declaration goose writes as text (`VerbatimDecl`). -/
  | verbatim (s : String)
  /-- `TypeDecl`: the descriptor `<name>.ty` of a defined type or alias (`alias`), or the
  underlying type `<X>.underlying` (`name` is `X'underlying`), with its type parameters' names;
  opaque if no body. -/
  | typeDecl (name : String) (typeParams : List String) (body : Option GoType) (alias : Bool)
  /-- `typeAssumptionsDecl`: a `TypeAssumptions` class, with its number of fields (a large
  package's classes go in modules of their own, `leanChunks`). -/
  | typeClass (s : String) (fields : Nat)
  /-- `packageAssumptionsDecl`: the package's `Assumptions` class. -/
  | pkgClass (s : String)

/-- The translation of a Go package. `funcs` are its translated functions; `decls` the
declarations of its generated file, in order. -/
structure Package where
  path : String
  name : String := ""
  /-- The imported packages, in the order goose initializes them (last first). -/
  imports : List Import := []
  funcs : List Func
  decls : List Decl := []
  /-- `[bootstrap]`'s prelude modules, if the package is bootstrapped. -/
  bootstrap : Option (List String) := none
  /-- The goose config trusts some declarations: the file imports the package's `TrustedCode`. -/
  trusted : Bool := false
  /-- goose's `-lean-root` mappings. -/
  leanRoots : List (String × String) := []
  /-- The paths of all the packages the source imports (those the config drops too), by which
  the printer splits a name `"<pkg path>.<name>"`. -/
  importPaths : List String := []

def Package.func? (p : Package) (name : String) : Option Func :=
  p.funcs.find? (·.name == name)

end Perennial.Goose.Out
