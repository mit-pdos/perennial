/-
The meaning of Lean goose's output (`Perennial/Goose/Out.lean`) in GooseLang.

`Out.Val.denote tys v` is the GooseLang `val` that `v` stands for once its type
parameters are instantiated with `tys`: each `Out` constructor maps to the
GooseLang constructor of the same name, each `Out.Prim` to the framework
definition it names, a literal `Out.Lit` to `intoVal` of the Lean value goose
writes (`#(W64 z)`, `#true`, ...), and a name to its UTF-8 bytes (`goStr`, which
agrees with `go!"..."` by `rfl`). The denotation is structural and makes no
choices: all of goose's choices are in `Perennial/Goose/Translate.lean`.

`Out.Package.FuncsUnfold p` is what the translation of a package says about the
Go runtime's functions: each translated function's name resolves to the
denotation of its `impl`, as the `<f>_unfold` fields of the package's
`Assumptions` class in the generated `.lean` file say it, one at a time.
-/
module

public import Perennial.Golang.Defn
public import Perennial.Goose.Out

@[expose] public section

namespace Perennial.Goose

/-- The UTF-8 bytes of `s`, as a `GoString`. Unlike `stringToGoString`, it reduces in
the kernel: `goStr "ab" = go!"ab"` by `rfl`. -/
def goStr (s : String) : GoString := s.toUTF8.data.toList.map (fun b => BitVec.ofNat 8 b.toNat)

/-- A byte list of the Go program as a `GoString`. -/
def bytesStr (bs : List Nat) : GoString := bs.map (BitVec.ofNat 8)

theorem goStr_test : goStr "github.com/x.f" = go!"github.com/x.f" := rfl

namespace Out

def ChanDir.denote : ChanDir → go.ChanDir
  | .sendrecv => .sendrecv
  | .sendonly => .sendonly
  | .recvonly => .recvonly

section types
variable (tys : List go.GoType)

mutual
def GoType.denote : GoType → go.GoType
  | .named n args => .Named (goStr n) (GoType.denoteList args)
  | .tparam i => tys.getD i default
  | .array n e => .ArrayType n (GoType.denote e)
  | .struct fs => .StructType (FieldDecl.denoteList fs)
  | .pointer e => .PointerType (GoType.denote e)
  | .func s => .FunctionType (Signature.denote s)
  | .interface es => .InterfaceType (InterfaceElem.denoteList es)
  | .slice e => .SliceType (GoType.denote e)
  | .map k e => .MapType (GoType.denote k) (GoType.denote e)
  | .chan d e => .ChannelType d.denote (GoType.denote e)
  | .alias _ t => GoType.denote t
def GoType.denoteList : List GoType → List go.GoType
  | [] => []
  | t :: ts => GoType.denote t :: GoType.denoteList ts
def FieldDecl.denoteList : List FieldDecl → List go.field_decl
  | [] => []
  | .field n t g :: fs => .Field (goStr n) (GoType.denote t) (goStr g) :: FieldDecl.denoteList fs
  | .embedded n t g :: fs =>
    .Embedded (goStr n) (GoType.denote t) (goStr g) :: FieldDecl.denoteList fs
def Signature.denote : Signature → go.signature
  | .mk ps v rs => .Signature (GoType.denoteList ps) v (GoType.denoteList rs)
def InterfaceElem.denoteList : List InterfaceElem → List go.InterfaceElem
  | [] => []
  | .method n s :: es => .MethodElem (goStr n) (Signature.denote s) :: InterfaceElem.denoteList es
  | .typeElem ts :: es => .TypeElem (TypeTerm.denoteList ts) :: InterfaceElem.denoteList es
def TypeTerm.denoteList : List TypeTerm → List go.type_term
  | [] => []
  | .term t :: ts => .TypeTerm (GoType.denote t) :: TypeTerm.denoteList ts
  | .underlying t :: ts => .TypeTermUnderlying (GoType.denote t) :: TypeTerm.denoteList ts
end

end types

def Binder.denote : Binder → Perennial.Binder
  | .anon => .BAnon
  | .named s => .BNamed s

def Op.denote : Op → GoOperator
  | .equals => .GoEquals | .lt => .GoLt | .le => .GoLe | .gt => .GoGt | .ge => .GoGe
  | .plus => .GoPlus | .sub => .GoSub | .mul => .GoMul | .div => .GoDiv
  | .remainder => .GoRemainder | .and => .GoAnd | .or => .GoOr | .xor => .GoXor
  | .bitClear => .GoBitClear | .shiftl => .GoShiftl | .shiftr => .GoShiftr

def UnOp.denote : UnOp → GoUnaryOperator
  | .pos => .GoPos | .neg => .GoNeg | .not => .GoNot | .complement => .GoComplement

section vals
variable [GooseExts] [GoGlobalContext] (tys : List go.GoType)

def Lit.denote : Lit → val
  | .unit => #()
  | .bool b => #b
  | .w64 z => #(W64 z)
  | .w32 z => #(W32 z)
  | .w16 z => #(W16 z)
  | .w8 z => #(W8 z)
  | .int z => #z
  | .str bs => #(bytesStr bs)

def Instr.denote : Instr → GoInstruction
  | .goOp o t => .GoOp o.denote (t.denote tys)
  | .goUnOp o t => .GoUnOp o.denote (t.denote tys)
  | .convert a b => .Convert (a.denote tys) (b.denote tys)
  | .load t => .GoLoad (t.denote tys)
  | .store t => .GoStore (t.denote tys)
  | .alloc t => .GoAlloc (t.denote tys)
  | .zeroVal t => .GoZeroVal (t.denote tys)
  | .funcResolve f ts => .FuncResolve (goStr f) (GoType.denoteList tys ts)

def Prim.denote : Prim → val
  | .exceptionDo => Perennial.exceptionDo
  | .exceptionSeq => Perennial.exceptionSeq
  | .doExecute => Perennial.doExecute
  | .doReturn => Perennial.doReturn
  | .doFor => Perennial.doFor
  | .doBreak => Perennial.doBreak
  | .doContinue => Perennial.doContinue
  | .shiftCount t => go.shiftCount (t.denote tys)

mutual
def Expr.denote : Expr → Perennial.Expr
  | .val v => .Val (Val.denote v)
  | .var x => .Var x
  | .recE f x e => .Rec f.denote x.denote (Expr.denote e)
  | .app e1 e2 => .App (Expr.denote e1) (Expr.denote e2)
  | .ite c e1 e2 => .If (Expr.denote c) (Expr.denote e1) (Expr.denote e2)
  | .pair e1 e2 => .Pair (Expr.denote e1) (Expr.denote e2)
  | .fst e => .Fst (Expr.denote e)
  | .snd e => .Snd (Expr.denote e)
  | .fork e => .Fork (Expr.denote e)
def Val.denote : Val → val
  | .lit l => l.denote
  | .instr i => .GoInstruction (i.denote tys)
  | .prim p => p.denote tys
  | .recV f x e => .RecV f.denote x.denote (Expr.denote e)
  | .untypedNil => .UntypedNil
end

end vals

/-- The denotation of the `impl` of the function `name` of `p` at the type arguments `tys`, if
`p` translates a function of that name with that many type parameters. -/
def Package.implOf [GooseExts] [GoGlobalContext] (p : Package) (name : String)
    (tys : List go.GoType) : Option val :=
  (p.func? name).bind fun f =>
    if tys.length == f.typeParams.length then some (f.impl.denote tys) else none

/-- What a package's translation says about its functions: the function named `name` of
package `p` resolves, at each list of type arguments of its arity, to its `impl`'s
denotation. -/
def Package.FuncsUnfold [GooseExts] [GoGlobalContext] [GoLocalContext] [GoSemanticsFunctions]
    (p : Package) : Prop :=
  ∀ (name : String) (tys : List go.GoType) (v : val), p.implOf name tys = some v →
    FuncUnfold (goStr (p.path ++ "." ++ name)) tys v

/-- The package's `initialize'` (`finalExtraDecls`): under `package.init`, which runs it at
most once, run the initialization of each import (`importInits`, in the order of
`p.imports`), the last one first, as goose does. (So far a package Lean goose translates has
no package variables or `init` functions.) -/
def initPackage [GooseExts] [GoGlobalContext] (pkgId : GoString) (importInits : List val) :
    val :=
  let doE (e : Perennial.Expr) : Perennial.Expr := .App (.Val Perennial.doExecute) e
  let seqE (e : Perennial.Expr) : Option Perennial.Expr → Perennial.Expr
    | none => e
    | some k => .App (.App (.Val Perennial.exceptionSeq) (Lam BAnon k)) e
  let body := importInits.foldl (fun e v => some (seqE (doE (.App (.Val v) (.Val #()))) e)) none
  LamV BAnon (.App (.Val (package.init pkgId))
    (Lam BAnon (.App (.Val Perennial.exceptionDo) (body.getD (doE (.Val #()))))))

/-- The denotation of a translated function's `impl` at the type arguments `tys`. -/
def implOf [GooseExts] [GoGlobalContext] (f : Except String Func) (tys : List go.GoType) :
    Except String val :=
  f.map (·.impl.denote tys)

end Out

end Perennial.Goose
