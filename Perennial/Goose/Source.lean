/-
Lean source for Lean goose's output: `Out.Package.source p` is a Lean term, in dot
notation, that elaborates to `p` at the type `Out.Package`. It is how a translation is
written into a generated file (`etc/goose-lean-code.py`).
-/
module

public import Perennial.Goose.Out
public import Perennial.Goose.Print

@[expose] public section

set_option autoImplicit false

namespace Perennial.Goose.Out

open Std (Format)

/-- `(.c a1 ... an)`, broken across lines if it does not fit. -/
def ctor (c : String) (args : List Format) : Format :=
  if args.isEmpty then .text ("." ++ c)
  else .paren (.nest 1 (.text ("." ++ c) ++ .join (args.map (.line ++ ·))))

def fStr (s : String) : Format := .text (quote s)
def fInt (z : Int) : Format := .text (if z < 0 then s!"({z})" else toString z)
def fList (xs : List Format) : Format := .sbracket (.joinSep xs ("," ++ .line))
def fBool (b : Bool) : Format := .text (if b then "true" else "false")

def ChanDir.source : ChanDir → Format
  | .sendrecv => ".sendrecv" | .sendonly => ".sendonly" | .recvonly => ".recvonly"

mutual
def GoType.source : GoType → Format
  | .named n args => ctor "named" [fStr n, fList (GoType.sourceList args)]
  | .tparam i => ctor "tparam" [toString i]
  | .array n e => ctor "array" [fInt n, GoType.source e]
  | .struct fs => ctor "struct" [fList (FieldDecl.sourceList fs)]
  | .pointer e => ctor "pointer" [GoType.source e]
  | .func s => ctor "func" [Signature.source s]
  | .interface es => ctor "interface" [fList (InterfaceElem.sourceList es)]
  | .slice e => ctor "slice" [GoType.source e]
  | .map k e => ctor "map" [GoType.source k, GoType.source e]
  | .chan d e => ctor "chan" [d.source, GoType.source e]
  | .alias n t => ctor "alias" [fStr n, GoType.source t]
  | .aliasNamed n as t => ctor "aliasNamed" [fStr n, fList (GoType.sourceList as), GoType.source t]
  | .namedLit n as => ctor "namedLit" [fStr n, fList (GoType.sourceList as)]
  | .anonStruct n ps t => ctor "anonStruct" [fStr n, fList (GoType.sourceList ps), GoType.source t]
def GoType.sourceList : List GoType → List Format
  | [] => []
  | t :: ts => GoType.source t :: GoType.sourceList ts
def FieldDecl.sourceList : List FieldDecl → List Format
  | [] => []
  | .field n t g :: fs => ctor "field" [fStr n, GoType.source t, fStr g] :: FieldDecl.sourceList fs
  | .embedded n t g :: fs =>
    ctor "embedded" [fStr n, GoType.source t, fStr g] :: FieldDecl.sourceList fs
def Signature.source : Signature → Format
  | .mk ps v rs => ctor "mk" [fList (GoType.sourceList ps), fBool v, fList (GoType.sourceList rs)]
def InterfaceElem.sourceList : List InterfaceElem → List Format
  | [] => []
  | .method n s :: es => ctor "method" [fStr n, Signature.source s] :: InterfaceElem.sourceList es
  | .typeElem ts :: es => ctor "typeElem" [fList (TypeTerm.sourceList ts)] :: InterfaceElem.sourceList es
def TypeTerm.sourceList : List TypeTerm → List Format
  | [] => []
  | .term t :: ts => ctor "term" [GoType.source t] :: TypeTerm.sourceList ts
  | .underlying t :: ts => ctor "underlying" [GoType.source t] :: TypeTerm.sourceList ts
end

def Binder.source : Binder → Format
  | .anon => ".anon"
  | .named s => ctor "named" [fStr s]

def Op.source (o : Op) : Format := .text ("." ++ match o with
  | .equals => "equals" | .lt => "lt" | .le => "le" | .gt => "gt" | .ge => "ge"
  | .plus => "plus" | .sub => "sub" | .mul => "mul" | .div => "div"
  | .remainder => "remainder" | .and => "and" | .or => "or" | .xor => "xor"
  | .bitClear => "bitClear" | .shiftl => "shiftl" | .shiftr => "shiftr")

def UnOp.source (o : UnOp) : Format := .text ("." ++ match o with
  | .pos => "pos" | .neg => "neg" | .not => "not" | .complement => "complement")


def Lit.source : Lit → Format
  | .unit => ".unit"
  | .bool b => ctor "bool" [fBool b]
  | .w64 z => ctor "w64" [fInt z] | .w32 z => ctor "w32" [fInt z]
  | .w16 z => ctor "w16" [fInt z] | .w8 z => ctor "w8" [fInt z]
  | .int z => ctor "int" [fInt z]
  | .str bs => ctor "str" [fList (bs.map fun b => .text (toString b))]
  | .rat n d => ctor "rat" [fInt n, .text (toString d)]
  | .name s => ctor "name" [fStr s]
  | .sliceNil => ".sliceNil" | .interfaceNil => ".interfaceNil"

def Instr.source : Instr → Format
  | .goOp o t => ctor "goOp" [o.source, t.source]
  | .goUnOp o t => ctor "goUnOp" [o.source, t.source]
  | .convert a b => ctor "convert" [a.source, b.source]
  | .load t => ctor "load" [t.source]
  | .store t => ctor "store" [t.source]
  | .alloc t => ctor "alloc" [t.source]
  | .zeroVal t => ctor "zeroVal" [t.source]
  | .funcResolve f ts => ctor "funcResolve" [fStr f, fList (GoType.sourceList ts)]
  | .methodResolve t m => ctor "methodResolve" [t.source, fStr m]
  | .globalVarAddr x => ctor "globalVarAddr" [fStr x]
  | .structFieldRef t f => ctor "structFieldRef" [t.source, fStr f]
  | .structFieldGet t f => ctor "structFieldGet" [t.source, fStr f]
  | .index t => ctor "index" [t.source]
  | .indexRef t => ctor "indexRef" [t.source]
  | .slice t => ctor "slice" [t.source]
  | .fullSlice t => ctor "fullSlice" [t.source]
  | .typeAssert t => ctor "typeAssert" [t.source]
  | .typeAssert2 t => ctor "typeAssert2" [t.source]
  | .compositeLiteral t => ctor "compositeLiteral" [t.source]
  | .selectStmt => ".selectStmt"

def Prim.source : Prim → Format
  | .exceptionDo => ".exceptionDo" | .exceptionSeq => ".exceptionSeq"
  | .doExecute => ".doExecute" | .doReturn => ".doReturn" | .doFor => ".doFor"
  | .doBreak => ".doBreak" | .doContinue => ".doContinue"
  | .shiftCount t => ctor "shiftCount" [t.source]
  | .wrapDefer => ".wrapDefer" | .wrapDeferRecover => ".wrapDeferRecover"
  | .recoverPanic => ".recoverPanic" | .catchBreak => ".catchBreak" | .catchLabel => ".catchLabel"
  | .doBreakTo => ".doBreakTo" | .doContinueTo => ".doContinueTo"
  | .sliceForRange t => ctor "sliceForRange" [t.source]
  | .arrayForRange n t => ctor "arrayForRange" [fInt n, t.source]
  | .arrayForRangePtr n t => ctor "arrayForRangePtr" [fInt n, t.source]
  | .arrayForRangeIndex n => ctor "arrayForRangeIndex" [fInt n]
  | .stringForRange => ".stringForRange"
  | .chanForRange t => ctor "chanForRange" [t.source]
  | .funcForRange n => ctor "funcForRange" [.text (toString n)]
  | .mapForRange k v => ctor "mapForRange" [k.source, v.source]
  | .chanReceive t => ctor "chanReceive" [t.source]
  | .chanSend t => ctor "chanSend" [t.source]
  | .mapLookup1 k v => ctor "mapLookup1" [k.source, v.source]
  | .mapLookup2 k v => ctor "mapLookup2" [k.source, v.source]
  | .mapInsert k => ctor "mapInsert" [k.source]
  | .globalAlloc x t => ctor "globalAlloc" [fStr x, t.source]
  | .packageInit p => ctor "packageInit" [fStr p]

mutual
def Expr.source : Expr → Format
  | .val v => ctor "val" [Val.source v]
  | .var x => ctor "var" [fStr x]
  | .recE f x e => ctor "recE" [f.source, x.source, Expr.source e]
  | .app a b => ctor "app" [Expr.source a, Expr.source b]
  | .ite c a b => ctor "ite" [Expr.source c, Expr.source a, Expr.source b]
  | .pair a b => ctor "pair" [Expr.source a, Expr.source b]
  | .fst e => ctor "fst" [Expr.source e]
  | .snd e => ctor "snd" [Expr.source e]
  | .fork e => ctor "fork" [Expr.source e]
  | .litValue l => ctor "litValue" [fList (KeyedElement.sourceList l)]
  | .selectClauses d cs => ctor "selectClauses" [Expr.sourceOpt d, fList (CommClause.sourceList cs)]
  | .let_ x a b => ctor "let_" [x.source, Expr.source a, Expr.source b]
  | .termLet x v e => ctor "termLet" [fStr x, Val.source v, Expr.source e]
def Expr.sourceOpt : Option Expr → Format
  | none => "none"
  | some e => .paren ("some" ++ .nest 1 (.line ++ Expr.source e))
def KeyedElement.sourceList : List KeyedElement → List Format
  | [] => []
  | .mk k v :: es => ctor "mk" [Key.sourceOpt k, Element.source v] :: KeyedElement.sourceList es
def Key.sourceOpt : Option Key → Format
  | none => "none"
  | some (.field f) => .paren ("some " ++ ctor "field" [fStr f])
  | some (.integer i) => .paren ("some " ++ ctor "integer" [fInt i])
  | some (.expression t e) => .paren ("some " ++ ctor "expression" [t.source, Expr.source e])
  | some (.litValue l) => .paren ("some " ++ ctor "litValue" [fList (KeyedElement.sourceList l)])
def Element.source : Element → Format
  | .expression t e => ctor "expression" [t.source, Expr.source e]
  | .litValue l => ctor "litValue" [fList (KeyedElement.sourceList l)]
def CommClause.sourceList : List CommClause → List Format
  | [] => []
  | .mk (.send t ch e) b :: cs =>
    ctor "mk" [ctor "send" [t.source, Expr.source ch, Expr.source e], Expr.source b] :: CommClause.sourceList cs
  | .mk (.recv t ch) b :: cs =>
    ctor "mk" [ctor "recv" [t.source, Expr.source ch], Expr.source b] :: CommClause.sourceList cs
def Val.source : Val → Format
  | .lit l => ctor "lit" [l.source]
  | .instr i => ctor "instr" [i.source]
  | .prim p => ctor "prim" [p.source]
  | .recV f x e => ctor "recV" [f.source, x.source, Expr.source e]
  | .untypedNil => ".untypedNil"
  | .global n => ctor "global" [fStr n]
  | .constRef n v => ctor "constRef" [fStr n, Val.source v]
end

def Func.source (f : Func) : Format :=
  .bracket "{ " (.joinSep [
    .text ("name := " ++ quote f.name),
    .text "typeParams := " ++ fList (f.typeParams.map fStr),
    .text "impl :=" ++ .nest 2 (.line ++ f.impl.source)] ("," ++ .line)) " }"

def Import.source (i : Import) : Format :=
  .text s!"\{ path := {quote i.path}, name := {quote i.name} }"

def Package.source (p : Package) : Format :=
  .bracket "{ " (.joinSep [
    .text ("path := " ++ quote p.path),
    .text ("name := " ++ quote p.name),
    .text "imports := " ++ fList (p.imports.map Import.source),
    .text "funcs := [" ++ .nest 2 (.line ++ .joinSep (p.funcs.map Func.source) ("," ++ .line)) ++
      "]"] ("," ++ .line)) " }"

end Perennial.Goose.Out
