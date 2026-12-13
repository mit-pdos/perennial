/-
Reading an export of goose-ast as data, without elaborating it.

An export (`Perennial/GoSource/<pkg>.lean`) is a Lean module whose definitions are terms of the
types of `Perennial/Goose/GoAst.lean`, in a small, regular subset of Lean's syntax: constructor
applications `(.c a b)` and `.c`, structure instances `{ f := v, ... }` (fields separated by
commas or newlines, omitted ones taking their defaults), lists, pairs, string literals (with
`LeanRawString`'s escapes), numbers, `true`/`false`, `none`/`some`, and names of the module's
earlier definitions (`decl0`, `typeDecls`, ...). `readPackage` parses that text into a generic
tree (`Node`) and decodes it into the `Go.Package` the module's `pkg` would elaborate to, so
that the compiled `goose-lean` can translate a package without elaborating its export
(which dominates the time otherwise). The decoders follow `GoAst.lean`'s declarations: when one
changes, so does its decoder here. The kernel-checkable route still elaborates the module.
-/
module

public import Perennial.Goose.GoAst
public import Std.Data.HashMap

public section

set_option autoImplicit false

namespace Perennial.Goose.ReadSource

open Go

/-- A term of the export syntax. -/
inductive Node where
  | str (s : String)
  | num (n : Int)
  /-- a name: `true`, `false`, `none`, or a definition of the module -/
  | name (s : String)
  /-- `.c a₁ ... aₙ` -/
  | ctor (c : String) (args : Array Node)
  | list (xs : Array Node)
  | tuple (xs : Array Node)
  | struct (fields : Array (String × Node))
  | some (x : Node)
deriving Inhabited

/-! ## Parsing -/

structure P where
  s : ByteArray
  i : Nat := 0

abbrev PM := StateT P (Except String)

def peek? : PM (Option Char) := do
  let p ← get
  return if h : p.i < p.s.size then some (Char.ofNat p.s[p.i].toNat) else none

def peek2? : PM (Option Char) := do
  let p ← get
  return if h : p.i + 1 < p.s.size then some (Char.ofNat p.s[p.i + 1].toNat) else none

def next : PM Unit := modify fun p => { p with i := p.i + 1 }

def fail {α : Type} (msg : String) : PM α := do
  throw s!"{msg} at byte {(← get).i}"

/-- Skip spaces, newlines and `--` comments. -/
partial def ws : PM Unit := do
  match ← peek? with
  | some c =>
    if c == ' ' || c == '\n' || c == '\t' || c == '\r' then next; ws
    else if c == '-' && (← peek2?) == some '-' then
      while (← peek?).any (· != '\n') do next
      ws
  | none => pure ()

def expect (c : Char) : PM Unit := do
  ws
  if (← peek?) == some c then next else fail s!"expected '{c}'"

def isIdentChar (c : Char) : Bool := c.isAlphanum || c == '_' || c == '\'' || c == '!' || c == '?'

partial def ident : PM String := do
  let mut out := ""
  while (← peek?).any isIdentChar do
    out := out.push (← peek?).get!
    next
  if out.isEmpty then fail "expected a name"
  return out

def hexVal (c : Char) : Nat :=
  if c.isDigit then c.toNat - 48 else if 'a' ≤ c && c ≤ 'f' then c.toNat - 87 else c.toNat - 55

/-- A string literal (`LeanRawString`): its bytes are UTF-8, as are those of an escape. -/
partial def strLit : PM String := do
  expect '"'
  let mut out : ByteArray := .empty
  repeat
    let p ← get
    let some b := p.s[p.i]? | fail "unterminated string"
    next
    if b == 34 then break -- '"'
    if b != 92 then out := out.push b; continue -- not '\'
    let some e ← peek? | fail "bad escape"
    next
    let esc (c : Char) : ByteArray := (String.singleton c).toUTF8
    match e with
    | 'n' => out := out ++ esc '\n'
    | 't' => out := out ++ esc '\t'
    | 'r' => out := out ++ esc '\r'
    | 'x' =>
      let a := (← peek?).getD '0'; next
      let b := (← peek?).getD '0'; next
      out := out ++ esc (Char.ofNat (hexVal a * 16 + hexVal b))
    | 'u' =>
      expect '{'
      let mut n := 0
      while (← peek?).any (· != '}') do
        n := n * 16 + hexVal (← peek?).get!
        next
      next
      out := out ++ esc (Char.ofNat n)
    | c => out := out ++ esc c
  match String.fromUTF8? out with
  | some s => return s
  | none => fail "a string literal that is not UTF-8"

partial def natLit : PM Nat := do
  let mut n := 0
  let mut any := false
  while (← peek?).any Char.isDigit do
    n := n * 10 + ((← peek?).get!.toNat - 48)
    next
    any := true
  if !any then fail "expected a number"
  return n

mutual
/-- A term. -/
partial def term : PM Node := do
  ws
  match ← peek? with
  | some '"' => return .str (← strLit)
  | some '[' =>
    next
    let mut xs := #[]
    ws
    if (← peek?) == some ']' then next; return .list xs
    repeat
      xs := xs.push (← term)
      ws
      match ← peek? with
      | some ',' => next
      | some ']' => next; break
      | _ => fail "expected ',' or ']'"
    return .list xs
  | some '{' =>
    next
    let mut fs := #[]
    repeat
      ws
      if (← peek?) == some '}' then next; break
      if (← peek?) == some ',' then next; continue
      let f ← ident
      ws
      expect ':'
      expect '='
      fs := fs.push (f, ← term)
    return .struct fs
  | some '(' =>
    next
    ws
    if (← peek?) == some '.' then
      next
      let c ← ident
      let mut args := #[]
      repeat
        ws
        if (← peek?) == some ')' then next; break
        args := args.push (← term)
      return .ctor c args
    if (← peek?) == some '-' then
      next
      let n ← natLit
      expect ')'
      return .num (-(n : Int))
    let first ← term
    ws
    if (← peek?) == some ')' then next; return first
    let mut xs := #[first]
    repeat
      ws
      match ← peek? with
      | some ',' => next; xs := xs.push (← term)
      | some ')' => next; break
      | _ => fail "expected ',' or ')'"
    return .tuple xs
  | some '.' =>
    next
    return .ctor (← ident) #[]
  | some c =>
    if c.isDigit then return .num (← natLit)
    let n ← ident
    if n == "some" then return .some (← term)
    return .name n
  | none => fail "unexpected end"
end

/-- The definitions of an export: each `def <name> : <type> := <term>`, and the one written
`def pkg : Package where <field> := <term> ...`. -/
partial def defs : PM (Array (String × Node)) := do
  let mut out := #[]
  repeat
    ws
    let some c ← peek? | break
    let w ← if isIdentChar c then ident else pure ""
    if w != "def" then
      -- a line of the header or the footer
      while (← peek?).any (· != '\n') do next
      continue
    ws
    let n ← ident
    -- the type, up to `:=` or `where`
    let mut isWhere := false
    repeat
      ws
      match ← peek? with
      | some ':' =>
        next
        if (← peek?) == some '=' then next; break
      | some c =>
        if isIdentChar c then
          let w ← ident
          if w == "where" then isWhere := true; break
        else next
      | none => fail "unexpected end in a definition"
    if !isWhere then
      out := out.push (n, ← term)
    else
      let mut fs := #[]
      repeat
        ws
        let p ← get
        let f ← ident
        if f == "end" || f == "def" then set p; break
        expect ':'
        expect '='
        fs := fs.push (f, ← term)
      out := out.push (n, .struct fs)
  return out

/-! ## Decoding -/

abbrev D := ReaderT (Std.HashMap String Node) (Except String)

/-- `n`, with a name of a definition of the module replaced by its term. -/
def resolve (n : Node) : D Node := do
  match n with
  | .name x =>
    if x == "true" || x == "false" || x == "none" then return n
    match (← read).get? x with
    | some t => return t
    | none => throw s!"unknown name {x}"
  | n => return n

class FromNode (α : Type) where
  dec : Node → D α

export FromNode (dec)

def err {α : Type} (what : String) : D α := throw s!"expected {what}"

instance : FromNode String := ⟨fun n => do match ← resolve n with | .str s => pure s | _ => err "a string"⟩
instance : FromNode Int := ⟨fun n => do match ← resolve n with | .num i => pure i | _ => err "an integer"⟩
instance : FromNode Nat := ⟨fun n => do match ← resolve n with | .num i => pure i.toNat | _ => err "a natural"⟩
instance : FromNode Bool := ⟨fun n => do
  match ← resolve n with | .name "true" => pure true | .name "false" => pure false | _ => err "a Boolean"⟩
instance {α : Type} [FromNode α] : FromNode (List α) := ⟨fun n => do
  match ← resolve n with
  | .list xs => xs.toList.mapM dec
  | _ => err "a list"⟩
instance {α : Type} [FromNode α] : FromNode (Option α) := ⟨fun n => do
  match ← resolve n with
  | .name "none" => pure none
  | .some x => some <$> dec x
  | _ => err "an option"⟩
instance {α β : Type} [FromNode α] [FromNode β] : FromNode (α × β) := ⟨fun n => do
  match ← resolve n with
  | .tuple #[a, b] => do pure (← dec a, ← dec b)
  | _ => err "a pair"⟩

/-- The constructor name and arguments of `n`. -/
def ctorOf (n : Node) : D (String × Array Node) := do
  match ← resolve n with
  | .ctor c args => pure (c, args)
  | _ => err "a constructor"

/-- The fields of a structure instance. -/
def fieldsOf (n : Node) : D (Array (String × Node)) := do
  match ← resolve n with
  | .struct fs => pure fs
  | _ => err "a structure instance"

/-- Field `f`, decoded, or `d` if it is omitted. -/
def fld {α : Type} [FromNode α] (fs : Array (String × Node)) (f : String) (d : Option α := none) : D α :=
  match fs.find? (·.1 == f) with
  | some (_, v) => dec v
  | none => match d with
    | some d => pure d
    | none => throw s!"missing field {f}"

def arg {α : Type} [FromNode α] (args : Array Node) (i : Nat) : D α :=
  match args[i]? with
  | some a => dec a
  | none => throw s!"missing argument {i}"

def enum {α : Type} (what : String) (tbl : List (String × α)) (n : Node) : D α := do
  let (c, _) ← ctorOf n
  match tbl.lookup c with
  | some v => pure v
  | none => throw s!"unknown {what} .{c}"

instance : FromNode BasicKind := ⟨enum "basic kind" [("bool", .bool), ("int", .int), ("int8", .int8),
  ("int16", .int16), ("int32", .int32), ("int64", .int64), ("uint", .uint), ("uint8", .uint8),
  ("uint16", .uint16), ("uint32", .uint32), ("uint64", .uint64), ("uintptr", .uintptr),
  ("float32", .float32), ("float64", .float64), ("complex64", .complex64),
  ("complex128", .complex128), ("string", .string), ("unsafePointer", .unsafePointer),
  ("untypedBool", .untypedBool), ("untypedInt", .untypedInt), ("untypedRune", .untypedRune),
  ("untypedFloat", .untypedFloat), ("untypedComplex", .untypedComplex),
  ("untypedString", .untypedString), ("untypedNil", .untypedNil)]⟩
instance : FromNode ChanDir := ⟨enum "channel direction" [("sendRecv", .sendRecv), ("sendOnly", .sendOnly), ("recvOnly", .recvOnly)]⟩
instance : FromNode Mode := ⟨enum "mode" [("novalue", .novalue), ("builtin", .builtin),
  ("typexpr", .typexpr), ("constant", .constant), ("variable", .variable),
  ("mapindex", .mapindex), ("value", .value), ("commaok", .commaok)]⟩
instance : FromNode BinOp := ⟨enum "operator" [("add", .add), ("sub", .sub), ("mul", .mul),
  ("quo", .quo), ("rem", .rem), ("and", .and), ("or", .or), ("xor", .xor), ("shl", .shl),
  ("shr", .shr), ("andNot", .andNot), ("land", .land), ("lor", .lor), ("eql", .eql),
  ("neq", .neq), ("lss", .lss), ("gtr", .gtr), ("leq", .leq), ("geq", .geq)]⟩
instance : FromNode UnOp := ⟨enum "operator" [("neg", .neg), ("pos", .pos), ("not", .not),
  ("xor", .xor), ("arrow", .arrow), ("addr", .addr)]⟩
instance : FromNode SelKind := ⟨enum "selection kind" [("fieldVal", .fieldVal), ("methodVal", .methodVal), ("methodExpr", .methodExpr)]⟩

mutual
partial def decTy (n : Node) : D Ty := do
  let (c, a) ← ctorOf n
  match c with
  | "basic" => .basic <$> arg a 0
  | "named" => do pure (.named (← arg a 0) (← arg a 1) (← decTys a[2]!))
  | "typeParam" => do pure (.typeParam (← arg a 0) (← arg a 1))
  | "pointer" => .pointer <$> decTy a[0]!
  | "slice" => .slice <$> decTy a[0]!
  | "array" => do pure (.array (← arg a 0) (← decTy a[1]!))
  | "map" => do pure (.map (← decTy a[0]!) (← decTy a[1]!))
  | "chan" => do pure (.chan (← arg a 0) (← decTy a[1]!))
  | "struct" => do
    let fs ← match ← resolve a[0]! with
      | .list xs => xs.toList.mapM fun f => do
        let (_, b) ← ctorOf f
        pure (Field.mk (← arg b 0) (← decTy b[1]!) (← arg b 2) (← arg b 3))
      | _ => err "fields"
    pure (.struct fs (← arg a 1))
  | "func" => do pure (.func (← decTys a[0]!) (← arg a 1) (← decTys a[2]!))
  | "interface" => do
    let ms ← match ← resolve a[0]! with
      | .list xs => xs.toList.mapM fun m => do
        let (_, b) ← ctorOf m
        pure (Method.mk (← arg b 0) (← arg b 1) (← decTy b[2]!))
      | _ => err "methods"
    pure (.interface ms (← decTys a[1]!) (← decTys a[2]!) (← decTys a[3]!))
  | "union" => do
    let ts ← match ← resolve a[0]! with
      | .list xs => xs.toList.mapM fun t => do
        let (_, b) ← ctorOf t
        pure (Term.mk (← arg b 0) (← decTy b[1]!))
      | _ => err "terms"
    pure (.union ts)
  | "tuple" => .tuple <$> decTys a[0]!
  | "unsupported" => .unsupported <$> arg a 0
  | "alias" => do pure (.alias (← arg a 0) (← arg a 1) (← decTys a[2]!) (← decTy a[3]!))
  | c => throw s!"unknown type .{c}"
partial def decTys (n : Node) : D (List Ty) := do
  match ← resolve n with
  | .list xs => xs.toList.mapM decTy
  | _ => err "a list of types"
end

instance : FromNode Ty := ⟨decTy⟩

instance : FromNode ConstVal := ⟨fun n => do
  let (c, a) ← ctorOf n
  match c with
  | "bool" => .bool <$> arg a 0
  | "string" => .string <$> arg a 0
  | "int" => .int <$> arg a 0
  | "float" => do pure (.float (← arg a 0) (← arg a 1))
  | "unsupported" => .unsupported <$> arg a 0
  | c => throw s!"unknown constant .{c}"⟩

instance : FromNode Info := ⟨fun n => do
  let fs ← fieldsOf n
  pure { ty := ← fld fs "ty", mode := ← fld fs "mode", val := ← fld fs "val" (some none),
         bits := ← fld fs "bits" (some none), pos := ← fld fs "pos" (some "") }⟩

instance : FromNode Obj := ⟨fun n => do
  let (c, a) ← ctorOf n
  match c with
  | "localVar" => do pure (.localVar (← arg a 0) (← arg a 1))
  | "pkgVar" => .pkgVar <$> arg a 0
  | "func" => do pure (.func (← arg a 0) (← arg a 1))
  | "const" => do pure (.const (← arg a 0) (← arg a 1) (← arg a 2))
  | "typeName" => pure .typeName
  | "builtin" => .builtin <$> arg a 0
  | "nil" => pure .nil
  | "pkgName" => .pkgName <$> arg a 0
  | "field" => pure .field
  | "none" => pure .none
  | c => throw s!"unknown object .{c}"⟩

instance : FromNode Selection := ⟨fun n => do
  let fs ← fieldsOf n
  pure { kind := ← fld fs "kind", recv := ← fld fs "recv", index := ← fld fs "index",
         indirect := ← fld fs "indirect", ptrRecv := ← fld fs "ptrRecv" (some false),
         addrHasMethod := ← fld fs "addrHasMethod" (some false), localRecv := ← fld fs "localRecv" (some "") }⟩

instance : FromNode Param := ⟨fun n => do
  let fs ← fieldsOf n
  pure { name := ← fld fs "name", ty := ← fld fs "ty" }⟩

mutual
partial def decExpr (n : Node) : D Expr := do
  let (c, a) ← ctorOf n
  match c with
  | "ident" => do pure (.ident (← arg a 0) (← arg a 1) (← arg a 2))
  | "basicLit" => .basicLit <$> arg a 0
  | "paren" => do pure (.paren (← decExpr a[0]!) (← arg a 1))
  | "unary" => do pure (.unary (← arg a 0) (← decExpr a[1]!) (← arg a 2))
  | "binary" => do pure (.binary (← arg a 0) (← decExpr a[1]!) (← decExpr a[2]!) (← arg a 3) (← arg a 4) (← arg a 5))
  | "call" => do pure (.call (← decExpr a[0]!) (← decExprs a[1]!) (← arg a 2) (← arg a 3))
  | "typeExpr" => .typeExpr <$> arg a 0
  | "star" => do pure (.star (← decExpr a[0]!) (← arg a 1))
  | "selector" => do pure (.selector (← decExpr a[0]!) (← arg a 1) (← arg a 2) (← arg a 3))
  | "fieldSel" => do pure (.fieldSel (← decExpr a[0]!) (← arg a 1) (← arg a 2) (← arg a 3))
  | "compositeLit" => do
    let elts ← match ← resolve a[1]! with
      | .list xs => xs.toList.mapM fun e => do
        let (k, b) ← ctorOf e
        match k with
        | "kv" => do pure (Elt.kv (← decExpr b[0]!) (← decExpr b[1]!))
        | "val" => Elt.val <$> decExpr b[0]!
        | k => throw s!"unknown element .{k}"
      | _ => err "elements"
    pure (.compositeLit (← arg a 0) elts (← arg a 2))
  | "index" => do pure (.index (← decExpr a[0]!) (← decExpr a[1]!) (← arg a 2))
  | "indexList" => do pure (.indexList (← decExpr a[0]!) (← arg a 1))
  | "slice" => do pure (.slice (← decExpr a[0]!) (← decOptExpr a[1]!) (← decOptExpr a[2]!) (← decOptExpr a[3]!) (← arg a 4))
  | "typeAssert" => do pure (.typeAssert (← decExpr a[0]!) (← arg a 1) (← arg a 2))
  | "funcLit" => do pure (.funcLit (← arg a 0) (← arg a 1) (← decStmts a[2]!) (← arg a 3))
  | "unsupported" => do pure (.unsupported (← arg a 0) (← arg a 1))
  | c => throw s!"unknown expression .{c}"
partial def decExprs (n : Node) : D (List Expr) := do
  match ← resolve n with
  | .list xs => xs.toList.mapM decExpr
  | _ => err "a list of expressions"
partial def decOptExpr (n : Node) : D (Option Expr) := do
  match ← resolve n with
  | .name "none" => pure none
  | .some x => some <$> decExpr x
  | _ => err "an optional expression"
partial def decOptStmt (n : Node) : D (Option Stmt) := do
  match ← resolve n with
  | .name "none" => pure none
  | .some x => some <$> decStmt x
  | _ => err "an optional statement"
partial def decStmts (n : Node) : D (List Stmt) := do
  match ← resolve n with
  | .list xs => xs.toList.mapM decStmt
  | _ => err "a list of statements"
partial def decCases (n : Node) : D (List CaseClause) := do
  match ← resolve n with
  | .list xs => xs.toList.mapM fun c => do
    let (_, b) ← ctorOf c
    let l ← match ← resolve b[0]! with
      | .name "none" => pure none
      | .some x => some <$> decExprs x
      | _ => err "a case list"
    pure (CaseClause.mk l (← arg b 1) (← decStmts b[2]!))
  | _ => err "case clauses"
partial def decComms (n : Node) : D (List CommClause) := do
  match ← resolve n with
  | .list xs => xs.toList.mapM fun c => do
    let (k, b) ← ctorOf c
    match k with
    | "dflt" => CommClause.dflt <$> decStmts b[0]!
    | "send" => do pure (CommClause.send (← decExpr b[0]!) (← decExpr b[1]!) (← decStmts b[2]!))
    | "recv" => do pure (CommClause.recv (← decExpr b[0]!) (← arg b 1) (← arg b 2) (← decExprs b[3]!) (← decStmts b[4]!))
    | k => throw s!"unknown select clause .{k}"
  | _ => err "select clauses"
partial def decStmt (n : Node) : D Stmt := do
  let (c, a) ← ctorOf n
  match c with
  | "expr" => .expr <$> decExpr a[0]!
  | "assign" => do pure (.assign (← decExprs a[0]!) (← decExprs a[1]!))
  | "define" => do pure (.define (← decExprs a[0]!) (← decExprs a[1]!))
  | "assignOp" => do pure (.assignOp (← arg a 0) (← decExpr a[1]!) (← decExpr a[2]!) (← arg a 3) (← arg a 4))
  | "incDec" => do pure (.incDec (← decExpr a[0]!) (← arg a 1))
  | "ret" => .ret <$> decExprs a[0]!
  | "ifS" => do pure (.ifS (← decOptStmt a[0]!) (← decExpr a[1]!) (← decStmts a[2]!) (← decOptStmt a[3]!))
  | "forS" => do pure (.forS (← decOptStmt a[0]!) (← decOptExpr a[1]!) (← decOptStmt a[2]!) (← decStmts a[3]!))
  | "range" => do pure (.range (← decOptExpr a[0]!) (← decOptExpr a[1]!) (← arg a 2) (← decExpr a[3]!) (← decStmts a[4]!))
  | "block" => .block <$> decStmts a[0]!
  | "varSpec" => do pure (.varSpec (← decExprs a[0]!) (← decExprs a[1]!))
  | "varDecl" => .varDecl <$> decStmts a[0]!
  | "constDecl" => .constDecl <$> decExprs a[0]!
  | "typeDecl" => pure .typeDecl
  | "brk" => pure .brk
  | "cont" => pure .cont
  | "brkTo" => .brkTo <$> arg a 0
  | "contTo" => .contTo <$> arg a 0
  | "fallthrough" => pure .fallthrough
  | "labeled" => do pure (.labeled (← arg a 0) (← decStmt a[1]!))
  | "switch" => do pure (.switch (← decOptStmt a[0]!) (← decOptExpr a[1]!) (← decCases a[2]!))
  | "typeSwitch" => do pure (.typeSwitch (← decOptStmt a[0]!) (← arg a 1) (← decExpr a[2]!) (← decCases a[3]!))
  | "go" => .go <$> decExpr a[0]!
  | "dfr" => .dfr <$> decExpr a[0]!
  | "send" => do pure (.send (← decExpr a[0]!) (← decExpr a[1]!))
  | "select" => .select <$> decComms a[0]!
  | "unsupported" => .unsupported <$> arg a 0
  | c => throw s!"unknown statement .{c}"
end

instance : FromNode Expr := ⟨decExpr⟩

instance : FromNode TypeParam := ⟨fun n => do
  let fs ← fieldsOf n
  pure { name := ← fld fs "name", constraint := ← fld fs "constraint" }⟩

instance : FromNode MethodSel := ⟨fun n => do
  let fs ← fieldsOf n
  pure { name := ← fld fs "name", id := ← fld fs "id", index := ← fld fs "index", sig := ← fld fs "sig",
         recvPtr := ← fld fs "recvPtr", recvName := ← fld fs "recvName", origin := ← fld fs "origin" }⟩

instance : FromNode TypeSpec := ⟨fun n => do
  let fs ← fieldsOf n
  pure { name := ← fld fs "name", isAlias := ← fld fs "isAlias", typeParams := ← fld fs "typeParams",
         defn := ← fld fs "defn", target := ← fld fs "target", isInterface := ← fld fs "isInterface",
         methodSet := ← fld fs "methodSet", ptrMethodSet := ← fld fs "ptrMethodSet", pos := ← fld fs "pos" }⟩

instance : FromNode Recv := ⟨fun n => do
  let fs ← fieldsOf n
  pure { name := ← fld fs "name", ty := ← fld fs "ty", typeName := ← fld fs "typeName" }⟩

instance : FromNode FuncDecl := ⟨fun n => do
  let fs ← fieldsOf n
  let body ← match fs.find? (·.1 == "body") with
    | some (_, b) => match ← resolve b with
      | .name "none" => pure none
      | .some x => some <$> decStmts x
      | _ => err "a body"
    | none => throw "missing field body"
  pure { name := ← fld fs "name", recv := ← fld fs "recv" (some none), isInit := ← fld fs "isInit" (some false),
         typeParams := ← fld fs "typeParams", params := ← fld fs "params", variadic := ← fld fs "variadic",
         results := ← fld fs "results", body, localTypes := ← fld fs "localTypes" (some []),
         hasBody := ← fld fs "hasBody" (some true), doc := ← fld fs "doc" (some ""), pos := ← fld fs "pos" }⟩

instance : FromNode ConstName := ⟨fun n => do
  let fs ← fieldsOf n
  pure { name := ← fld fs "name", info := ← fld fs "info" }⟩
instance : FromNode ConstSpec := ⟨fun n => do
  let fs ← fieldsOf n
  pure { names := ← fld fs "names", comment := ← fld fs "comment" (some "") }⟩
instance : FromNode VarName := ⟨fun n => do
  let fs ← fieldsOf n
  pure { name := ← fld fs "name", ty := ← fld fs "ty", blankName := ← fld fs "blankName" }⟩
instance : FromNode VarSpec := ⟨fun n => do
  let fs ← fieldsOf n
  pure { names := ← fld fs "names", hasValues := ← fld fs "hasValues", source := ← fld fs "source",
         declaresTypes := ← fld fs "declaresTypes" (some false) }⟩

instance : FromNode Decl := ⟨fun n => do
  let (c, a) ← ctorOf n
  match c with
  | "func" => .func <$> arg a 0
  | "consts" => .consts <$> arg a 0
  | "vars" => .vars <$> arg a 0
  | "types" => .types <$> arg a 0
  | "unsupported" => do pure (.unsupported (← arg a 0) (← arg a 1))
  | c => throw s!"unknown declaration .{c}"⟩

instance : FromNode Initializer := ⟨fun n => do
  let fs ← fieldsOf n
  pure { lhs := ← fld fs "lhs", rhs := ← fld fs "rhs" }⟩
instance : FromNode TypeDecl := ⟨fun n => do
  let fs ← fieldsOf n
  pure { pkg := ← fld fs "pkg", name := ← fld fs "name", typeParams := ← fld fs "typeParams",
         underlying := ← fld fs "underlying" }⟩
instance : FromNode Import := ⟨fun n => do
  let fs ← fieldsOf n
  pure { path := ← fld fs "path", name := ← fld fs "name", spec := ← fld fs "spec" (some "") }⟩
instance : FromNode Config := ⟨fun n => do
  let fs ← fieldsOf n
  pure { translate := ← fld fs "translate" (some ["*"]), imports := ← fld fs "imports" (some ["*"]),
         trusted := ← fld fs "trusted" (some []), skip := ← fld fs "skip" (some []),
         skipEntries := ← fld fs "skipEntries" (some []),
         extraTranslated := ← fld fs "extraTranslated" (some []), bootstrap := ← fld fs "bootstrap" (some none),
         translateTypes := ← fld fs "translateTypes" (some false),
         translateTypesExceptStructs := ← fld fs "translateTypesExceptStructs" (some false) }⟩
instance : FromNode TypeDef := ⟨fun n => do
  let fs ← fieldsOf n
  pure { name := ← fld fs "name", named := ← fld fs "named", defn := ← fld fs "defn",
         pkgLevel := ← fld fs "pkgLevel" (some true), pos := ← fld fs "pos" (some "") }⟩
instance : FromNode LayoutQuery := ⟨fun n => do
  let fs ← fieldsOf n
  pure { builtin := ← fld fs "builtin", ty := ← fld fs "ty", pos := ← fld fs "pos" }⟩
instance : FromNode Package := ⟨fun n => do
  let fs ← fieldsOf n
  pure { path := ← fld fs "path", name := ← fld fs "name", imports := ← fld fs "imports",
         decls := ← fld fs "decls", typeDecls := ← fld fs "typeDecls", config := ← fld fs "config" (some {}),
         initOrder := ← fld fs "initOrder" (some []), allTypes := ← fld fs "allTypes" (some []),
         layoutQueries := ← fld fs "layoutQueries" (some []), layoutModelled := ← fld fs "layoutModelled" (some []),
         depSkips := ← fld fs "depSkips" (some []), sharedLoopVars := ← fld fs "sharedLoopVars" (some []),
         leanRoots := ← fld fs "leanRoots" (some []) }⟩

/-- The package of an export's text: its definition `pkg`. -/
def readPackage (text : String) : Except String Package := do
  let (ds, _) ← defs.run { s := text.toUTF8 }
  let env : Std.HashMap String Node := ds.foldl (fun m (n, t) => m.insert n t) {}
  let some p := env.get? "pkg" | throw "no definition pkg"
  (dec p : D Package).run env

end Perennial.Goose.ReadSource
