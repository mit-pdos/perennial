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

/-- The framework's definitions that goose refers to. -/
inductive Prim where
  | exceptionDo | exceptionSeq | doExecute | doReturn
  | doFor | doBreak | doContinue
  /-- `go.shiftCount t` -/
  | shiftCount (t : GoType)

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

/-- GooseLang `val`. -/
inductive Val where
  | lit (l : Lit)
  | instr (i : Instr)
  | prim (p : Prim)
  | recV (f x : Binder) (e : Expr)
  | untypedNil
end

instance : Inhabited Expr := ⟨.val (.lit .unit)⟩
instance : Inhabited Val := ⟨.lit .unit⟩
instance : Inhabited GoType := ⟨.basic "bool"⟩

/-! The derived forms of `Perennial/GooseLang/Lang.lean`, which denote the same terms. -/

abbrev Expr.lam (x : Binder) (e : Expr) : Expr := .recE .anon x e
abbrev Expr.let_ (x : Binder) (e1 e2 : Expr) : Expr := .app (.lam x e2) e1
abbrev Expr.seq (e1 e2 : Expr) : Expr := .let_ .anon e1 e2
abbrev Val.lamV (x : Binder) (e : Expr) : Val := .recV .anon x e

abbrev Expr.lit (l : Lit) : Expr := .val (.lit l)
abbrev Expr.instr (i : Instr) : Expr := .val (.instr i)
abbrev Expr.prim (p : Prim) : Expr := .val (.prim p)
abbrev Expr.unit : Expr := .lit .unit

/-- A translated function (without a receiver). -/
structure Func where
  /-- The Go name, `f`, or `init.<i>` for the `i`th `init` function. -/
  name : String
  /-- The names of its type parameters, which its `impl` refers to by position (`tparam i`). -/
  typeParams : List String
  impl : Val

/-- An imported package: its path, and its Go package name. -/
structure Import where
  path : String
  name : String

/-- The translation of a Go package. So far: its imports and its translated functions; its
initialization is that of its imports (`initPackage`, `Perennial/Goose/Denote.lean`). -/
structure Package where
  path : String
  name : String := ""
  /-- The imported packages, in the order goose initializes them (last first). -/
  imports : List Import := []
  funcs : List Func

def Package.func? (p : Package) (name : String) : Option Func :=
  p.funcs.find? (·.name == name)

end Perennial.Goose.Out
