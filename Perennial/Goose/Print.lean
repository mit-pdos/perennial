/-
Printing Lean goose's output as Lean source.

`Out.Val.toLean v` is the Lean term, in the constructor syntax of the Go translator's printer
(`goose/glang/lean.go`: `LamV`, `Let`, `Seq`, `App`, `Val`, `GoInstruction`, `#(W64 z)`, ...),
whose elaboration is `v.denote` at the declaration's type parameters `«T#tp»`-style names
`tparams` (the type parameters' Go names). Up to whitespace (the Go printer breaks lines after some binders) and the names it
uses for the same terms (`go.untypedBool` for `go.bool`, `Foo.ty` for
`go.GoType.Named go!"<pkg>.Foo" []`), it is the text that the Go translator writes for the same
function, which makes the two translators' outputs comparable as text
(`Perennial/Goose/Equiv/`).
-/
module

public import Perennial.Goose.Out
public import Perennial.Goose.Naming

@[expose] public section

set_option autoImplicit false

namespace Perennial.Goose.Out

/-- `LeanRawString` -/
def quote (s : String) : String := Naming.rawString s

/-- `isAtomic` -/
def isAtomic (s : String) : Bool :=
  !s.any (fun c => c == ' ' || c == '\n' || c == '\t') ||
  (s.startsWith "go!\"" && (s.toList.filter (· == '"')).length == 2 && s.endsWith "\"") ||
  (s.startsWith "(" && s.endsWith ")" && balanced s) ||
  (s.startsWith "[" && s.endsWith "]" && balanced s) ||
  (s.startsWith "#(" && isAtomic' (s.drop 1).toString)
where
  /-- The first bracket of `s` closes at its end, outside string literals. -/
  balanced (s : String) : Bool := Id.run do
    let cs := s.toList
    let mut depth : Int := 0
    let mut inStr := false
    let mut esc := false
    let mut i := 0
    for c in cs do
      i := i + 1
      if inStr then
        if esc then esc := false
        else if c == '\\' then esc := true
        else if c == '"' then inStr := false
      else if c == '"' then inStr := true
      else if c == '(' || c == '[' then depth := depth + 1
      else if c == ')' || c == ']' then
        depth := depth - 1
        if depth == 0 && i != cs.length then return false
    return true
  isAtomic' (s : String) : Bool := s.startsWith "(" && s.endsWith ")" && balanced s

def lparen (s : String) : String := if isAtomic s then s else "(" ++ s ++ ")"

/-- `lapp f args` -/
def lapp (f : String) (args : List String) : String :=
  "(" ++ " ".intercalate (lparen f :: args.map lparen) ++ ")"

/-- `eLetLike head args body`: `head` applied to `args`, and `body` on a new line. -/
def letLike (head : String) (args : List String) (body : String) : String :=
  "(" ++ " ".intercalate (head :: args.map lparen) ++ "\n" ++ lparen body ++ ")"

/-- `glang.TypeParamName`: the Lean binder of the `i`th type parameter `p`. -/
def typeParamName (p : String) (i : Nat) : String :=
  if p == "_" then s!"_#tp{i}" else p ++ "#tp"

def goStrLit (s : String) : String := "go!" ++ quote s

def listLit (xs : List String) : String := "[" ++ ", ".intercalate xs ++ "]"

def ChanDir.toLean : ChanDir → String
  | .sendrecv => "go.ChanDir.sendrecv" | .sendonly => "go.ChanDir.sendonly"
  | .recvonly => "go.ChanDir.recvonly"

/-- The name goose writes for a predeclared type. -/
def basicName (n : String) : Option String :=
  match n with
  | "deferType" => some "deferType"
  | "unsafe.Pointer" => some "«unsafe».Pointer"
  | "untyped int" => some "go.untypedInt"
  | "untyped float" => some "go.untypedFloat"
  | "untyped nil" => some "go.untypedNil"
  | "untyped bool" => some "go.untypedBool"
  | "untyped string" => some "go.untypedString"
  | "untyped rune" => some "go.untypedRune"
  | "bool" | "int" | "int8" | "int16" | "int32" | "int64" | "uint" | "uint8" | "uint16"
  | "uint32" | "uint64" | "uintptr" | "float32" | "float64" | "complex64" | "complex128"
  | "string" | "byte" | "rune" | "any" | "error" | "comparable" => some ("go." ++ n)
  | _ => none

/-- How printed code refers to declarations: by Lean name where goose declares one (a
function's `GoString` name, a named type's descriptor `T.ty`), so that the printed term is
the one the Go translator writes. -/
structure Naming where
  /-- The Lean name of the function `"<pkg path>.<name>"` or predeclared `"<name>"`. -/
  func : String → Option String := fun _ => none
  /-- The Lean name of the descriptor of the named type `"<pkg path>.<Name>"`. -/
  type : String → Option String := fun _ => none

section
variable (tparams : List String) (nm : Naming := {})

mutual
def GoType.toLean : GoType → String
  | .named n [] => match basicName n, nm.type n with
    | some b, _ => b
    | none, some t => t
    | none, none => lapp "go.GoType.Named" [goStrLit n, "[]"]
  | .named n args => match nm.type n with
    | some t => lapp t (GoType.toLeanList args)
    | none => lapp "go.GoType.Named" [goStrLit n, listLit (GoType.toLeanList args)]
  | .tparam i => "«" ++ typeParamName (tparams.getD i "_") i ++ "»"
  | .array n e => lapp "go.GoType.ArrayType" [toString n, GoType.toLean e]
  | .struct fs => lapp "go.GoType.StructType" ["[" ++ ",\n".intercalate (FieldDecl.toLeanList fs) ++ "]"]
  | .pointer e => lapp "go.GoType.PointerType" [GoType.toLean e]
  | .func s => lapp "go.GoType.FunctionType" [Signature.toLean s]
  | .interface es => lapp "go.GoType.InterfaceType" [listLit (InterfaceElem.toLeanList es)]
  | .slice e => lapp "go.GoType.SliceType" [GoType.toLean e]
  | .map k e => lapp "go.GoType.MapType" [GoType.toLean k, GoType.toLean e]
  | .chan d e => lapp "go.GoType.ChannelType" [d.toLean, GoType.toLean e]
  | .alias n t => (basicName n).getD (GoType.toLean t)
  | .namedLit n args => lapp "go.GoType.Named" [goStrLit n, listLit (GoType.toLeanList args)]
  | .anonStruct n [] _ => Naming.leanIdent (n ++ "'underlying")
  | .anonStruct n ps _ => lapp (Naming.leanIdent (n ++ "'underlying")) (GoType.toLeanList ps)
  | .aliasNamed n [] t => match nm.type n with
    | some d => d
    | none => GoType.toLean t
  | .aliasNamed n args t => match nm.type n with
    | some d => lapp d (GoType.toLeanList args)
    | none => GoType.toLean t
def GoType.toLeanList : List GoType → List String
  | [] => []
  | t :: ts => GoType.toLean t :: GoType.toLeanList ts
def FieldDecl.toLeanList : List FieldDecl → List String
  | [] => []
  | .field n t "" :: fs => lapp "go.field_decl.FieldDecl" [goStrLit n, GoType.toLean t] ::
    FieldDecl.toLeanList fs
  | .field n t g :: fs => lapp "go.field_decl.Field" [goStrLit n, GoType.toLean t, goStrLit g] ::
    FieldDecl.toLeanList fs
  | .embedded n t "" :: fs => lapp "go.field_decl.EmbeddedField" [goStrLit n, GoType.toLean t] ::
    FieldDecl.toLeanList fs
  | .embedded n t g :: fs =>
    lapp "go.field_decl.Embedded" [goStrLit n, GoType.toLean t, goStrLit g] ::
    FieldDecl.toLeanList fs
def Signature.toLean : Signature → String
  | .mk ps v rs => lapp "go.signature.Signature"
    [listLit (GoType.toLeanList ps), toString v, listLit (GoType.toLeanList rs)]
def InterfaceElem.toLeanList : List InterfaceElem → List String
  | [] => []
  | .method n s :: es => lapp "go.InterfaceElem.MethodElem" [goStrLit n, Signature.toLean s] ::
    InterfaceElem.toLeanList es
  | .typeElem ts :: es => lapp "go.InterfaceElem.TypeElem" [listLit (TypeTerm.toLeanList ts)] ::
    InterfaceElem.toLeanList es
def TypeTerm.toLeanList : List TypeTerm → List String
  | [] => []
  | .term t :: ts => lapp "go.type_term.TypeTerm" [GoType.toLean t] :: TypeTerm.toLeanList ts
  | .underlying t :: ts =>
    lapp "go.type_term.TypeTermUnderlying" [GoType.toLean t] :: TypeTerm.toLeanList ts
end

def Binder.toLean : Binder → String
  | .anon => "BAnon"
  | .named s => quote s

def Op.toLean : Op → String
  | .equals => "GoEquals" | .lt => "GoLt" | .le => "GoLe" | .gt => "GoGt" | .ge => "GoGe"
  | .plus => "GoPlus" | .sub => "GoSub" | .mul => "GoMul" | .div => "GoDiv"
  | .remainder => "GoRemainder" | .and => "GoAnd" | .or => "GoOr" | .xor => "GoXor"
  | .bitClear => "GoBitClear" | .shiftl => "GoShiftl" | .shiftr => "GoShiftr"

def UnOp.toLean : UnOp → String
  | .pos => "GoPos" | .neg => "GoNeg" | .not => "GoNot" | .complement => "GoComplement"

def zLit (z : Int) : String := if z < 0 then s!"({z})" else toString z

/-- A byte list as goose writes a string literal: `go!"..."` if it is UTF-8, else its bytes. -/
def bytesLit (bs : List Nat) : String :=
  match String.fromUTF8? (ByteArray.mk (bs.map (·.toUInt8)).toArray) with
  | some s => goStrLit s
  | none => "(" ++ listLit (bs.map (s!"W8 {·}")) ++ " : GoString)"

def Lit.toLean : Lit → String
  | .unit => "#()"
  | .bool b => if b then "#true" else "#false"
  | .w64 z => s!"#(W64 {zLit z})" | .w32 z => s!"#(W32 {zLit z})"
  | .w16 z => s!"#(W16 {zLit z})" | .w8 z => s!"#(W8 {zLit z})"
  | .int z => s!"#({z} : Int)"
  | .str bs => let s := bytesLit bs; if s.startsWith "(" then "#" ++ s else "#(" ++ s ++ ")"
  | .rat n d => s!"#(mkRat ({n} : Int) {d})"
  | .name s => "#(" ++ goStrLit s ++ ")"
  | .sliceNil => "#slice.nil"
  | .interfaceNil => "#GoInterface.nil"

def Instr.toLean : Instr → String
  | .goOp o t => lapp "GoOp" [o.toLean, t.toLean tparams nm]
  | .goUnOp o t => lapp "GoUnOp" [o.toLean, t.toLean tparams nm]
  | .convert a b => lapp "Convert" [a.toLean tparams nm, b.toLean tparams nm]
  | .load t => lapp "GoLoad" [t.toLean tparams nm]
  | .store t => lapp "GoStore" [t.toLean tparams nm]
  | .alloc t => lapp "GoAlloc" [t.toLean tparams nm]
  | .zeroVal t => lapp "GoZeroVal" [t.toLean tparams nm]
  | .funcResolve f ts =>
    lapp "FuncResolve" [(nm.func f).getD (goStrLit f), listLit (GoType.toLeanList tparams nm ts)]
  | .methodResolve t m => lapp "MethodResolve" [t.toLean tparams nm, goStrLit m]
  | .globalVarAddr x => lapp "GlobalVarAddr" [(nm.func x).getD (goStrLit x)]
  | .structFieldRef t f => lapp "StructFieldRef" [t.toLean tparams nm, goStrLit f]
  | .structFieldGet t f => lapp "StructFieldGet" [t.toLean tparams nm, goStrLit f]
  | .index t => lapp "Index" [t.toLean tparams nm]
  | .indexRef t => lapp "IndexRef" [t.toLean tparams nm]
  | .slice t => lapp "Slice" [t.toLean tparams nm]
  | .fullSlice t => lapp "FullSlice" [t.toLean tparams nm]
  | .typeAssert t => lapp "TypeAssert" [t.toLean tparams nm]
  | .typeAssert2 t => lapp "TypeAssert2" [t.toLean tparams nm]
  | .compositeLiteral t => lapp "CompositeLiteral" [t.toLean tparams nm]
  | .selectStmt => "SelectStmt"

def Prim.toLean : Prim → String
  | .exceptionDo => "exceptionDo" | .exceptionSeq => "exceptionSeq" | .doExecute => "doExecute"
  | .doReturn => "doReturn" | .doFor => "doFor" | .doBreak => "doBreak"
  | .doContinue => "doContinue"
  | .shiftCount t => lapp "go.shiftCount" [t.toLean tparams nm]
  | .globalAlloc x t => lapp "go.GlobalAlloc" [(nm.func x).getD (goStrLit x), t.toLean tparams nm]
  | .packageInit p => lapp "package.init" [Naming.pkgId p]
  | .wrapDefer => "wrapDefer" | .wrapDeferRecover => "wrapDeferRecover"
  | .recoverPanic => "recoverPanic" | .catchBreak => "catchBreak" | .catchLabel => "catchLabel"
  | .doBreakTo => "doBreakTo" | .doContinueTo => "doContinueTo"
  | .sliceForRange t => lapp "slice.forRange" [t.toLean tparams nm]
  | .arrayForRange n t => lapp "array.forRange" [toString n, t.toLean tparams nm]
  | .arrayForRangePtr n t => lapp "array.forRangePtr" [toString n, t.toLean tparams nm]
  | .arrayForRangeIndex n => lapp "array.forRangeIndex" [toString n]
  | .stringForRange => "string.forRange"
  | .chanForRange t => lapp "chan.forRange" [t.toLean tparams nm]
  | .funcForRange n => lapp "func.forRange" [toString n]
  | .mapForRange k v => lapp "map.forRange" [k.toLean tparams nm, v.toLean tparams nm]
  | .chanReceive t => lapp "chan.receive" [t.toLean tparams nm]
  | .chanSend t => lapp "chan.send" [t.toLean tparams nm]
  | .mapLookup1 k v => lapp "map.lookup1" [k.toLean tparams nm, v.toLean tparams nm]
  | .mapLookup2 k v => lapp "map.lookup2" [k.toLean tparams nm, v.toLean tparams nm]
  | .mapInsert k => lapp "map.insert" [k.toLean tparams nm]

/-- Whether goose's printer writes the application of `f` with its argument on a new line
(`eLetLike "App"`): the statement forms `exceptionDo e`, `doExecute e`, `doReturn e`,
`wrapDefer e`, `recoverPanic e`, `exceptionSeq k e`, `doFor c b p` and the `forRange`s. -/
def breaksApp : Expr → Bool
  | .val (.prim p) => match p with
    | .exceptionDo | .recoverPanic | .wrapDefer | .wrapDeferRecover | .doReturn | .doExecute
    | .arrayForRangeIndex _ => true
    | _ => false
  | .app (.val (.prim p)) _ => match p with
    | .exceptionSeq | .sliceForRange _ | .arrayForRange _ _ | .arrayForRangePtr _ _
    | .stringForRange | .chanForRange _ | .funcForRange _ | .mapForRange _ _ => true
    | _ => false
  | .app (.app (.val (.prim .doFor)) _) _ => true
  | _ => false

/-- `e` is `Val #b` -/
def isBoolVal (b : Bool) : Expr → Bool
  | .val (.lit (.bool c)) => b == c
  | _ => false

mutual
def Expr.toLean : Expr → String
  | .val v => lapp "Val" [Val.toLean v]
  | .var x => lapp "Var" [quote x]
  | .let_ .anon e1 e2 => letLike "Seq" [Expr.toLean e1] (Expr.toLean e2)
  | .let_ x e1 e2 => letLike "Let" [x.toLean, Expr.toLean e1] (Expr.toLean e2)
  | .recE .anon x e => letLike "Lam" [x.toLean] (Expr.toLean e)
  | .recE f x e => lapp "Rec" [f.toLean, x.toLean, Expr.toLean e]
  | .app e1 e2 =>
    if breaksApp e1 then letLike "App" [Expr.toLean e1] (Expr.toLean e2)
    else lapp "App" [Expr.toLean e1, Expr.toLean e2]
  | .ite c e1 e2 =>
    -- `&&` and `||` (`BinaryExpr`) are on one line, an `if` statement (`IfExpr`) on three
    if isBoolVal false e2 || isBoolVal true e1 then
      lapp "If" [Expr.toLean c, Expr.toLean e1, Expr.toLean e2]
    else "(If " ++ lparen (Expr.toLean c) ++ "\n" ++ lparen (Expr.toLean e1) ++ "\n" ++
      lparen (Expr.toLean e2) ++ ")"
  | .pair e1 e2 => lapp "Pair" [Expr.toLean e1, Expr.toLean e2]
  | .fst e => lapp "Fst" [Expr.toLean e]
  | .snd e => lapp "Snd" [Expr.toLean e]
  | .fork e => letLike "Fork" [] (Expr.toLean e)
  | .litValue l => lapp "LiteralValue" [listLit (KeyedElement.toLeanList l)]
  | .selectClauses d cs => lapp "SelectStmtClauses"
    [Expr.toLeanOpt d, "[" ++ ",\n".intercalate (CommClause.toLeanList cs) ++ "]"]
  | .termLet x v e => "(let " ++ Naming.leanIdent x ++ " := " ++ Val.toLean v ++ ";\n" ++ Expr.toLean e ++ ")"
def Expr.toLeanOpt : Option Expr → String
  | none => "none"
  | some e => lapp "some" [Expr.toLean e]
def KeyedElement.toLeanList : List KeyedElement → List String
  | [] => []
  | .mk k v :: es => lapp "KeyedElement" [Key.toLeanOpt k, Element.toLean v] :: KeyedElement.toLeanList es
def Key.toLeanOpt : Option Key → String
  | none => "none"
  | some (.field f) => lapp "some" [lapp "KeyField" [goStrLit f]]
  | some (.integer i) => lapp "some" [lapp "KeyInteger" [zLit i]]
  | some (.expression t e) => lapp "some" [lapp "KeyExpression" [t.toLean tparams nm, Expr.toLean e]]
  | some (.litValue l) => lapp "some" [lapp "KeyLiteralValue" [listLit (KeyedElement.toLeanList l)]]
def Element.toLean : Element → String
  | .expression t e => lapp "ElementExpression" [t.toLean tparams nm, Expr.toLean e]
  | .litValue l => lapp "ElementLiteralValue" [listLit (KeyedElement.toLeanList l)]
def CommClause.toLeanList : List CommClause → List String
  | [] => []
  | .mk (.send t ch e) b :: cs =>
    lapp "CommClause" [lapp "SendCase" [t.toLean tparams nm, Expr.toLean ch, Expr.toLean e], Expr.toLean b] ::
      CommClause.toLeanList cs
  | .mk (.recv t ch) b :: cs =>
    lapp "CommClause" [lapp "RecvCase" [t.toLean tparams nm, Expr.toLean ch], Expr.toLean b] ::
      CommClause.toLeanList cs
def Val.toLean : Val → String
  | .lit l => l.toLean
  | .instr i => lapp "GoInstruction" [i.toLean tparams nm]
  | .prim p => p.toLean tparams nm
  | .recV .anon x e => letLike "LamV" [x.toLean] (Expr.toLean e)
  | .recV f x e => lapp "RecV" [f.toLean, x.toLean, Expr.toLean e]
  | .untypedNil => "UntypedNil"
  | .global n => Naming.leanIdent n
  | .constRef n _ => Naming.leanIdent n
end

end

end Perennial.Goose.Out
