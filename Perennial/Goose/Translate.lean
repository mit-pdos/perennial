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
  /-- The current function's results. -/
  results : List Go.Param := []

abbrev M := ReaderT Ctx (Except String)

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
  | .struct fs => .struct (Field.substList args fs)
  | .func ps v rs => .func (Ty.substList args ps) v (Ty.substList args rs)
  | .tuple ts => .tuple (Ty.substList args ts)
  | .interface ms es => .interface (Method.substList args ms) (Ty.substList args es)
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
end

end Go

/-- `t.Underlying()` -/
def underlying (t : Ty) : M Ty := do
  match t with
  | .named p n args =>
    match (← read).pkg.typeDecls.find? (fun d => d.pkg == p && d.name == n) with
    | some d => pure (d.underlying.subst args)
    | none => nope s!"no declaration of the type {p}.{n}"
  | t => pure t

/-- `types.Identical` -/
def identical (a b : Ty) : Bool := a.beq b

def isTypeParam : Ty → Bool
  | .typeParam _ _ => true
  | _ => false

/-- Is `t` a named type in the sense of the Go spec (a defined or predeclared type or a type
parameter), which assignability treats specially? -/
def isNamed : Ty → Bool
  | .named _ _ _ | .basic _ | .typeParam _ _ => true
  | _ => false

/-- `types.AssignableTo v t`, for the types Lean goose supports so far: it fails (rather than
answering `false`) where an answer would need more of `go/types` (interfaces, channels). -/
def assignableTo (v t : Ty) : M Bool := do
  if identical v t then return true
  let vu ← underlying v
  let tu ← underlying t
  match vu, tu with
  | .interface _ _, _ | _, .interface _ _ => unsupported "assignability to or from an interface"
  | .chan _ _, _ => unsupported "assignability of a channel"
  | _, _ => pure ()
  if identical vu tu && !isTypeParam v && !isTypeParam t && (!isNamed v || !isNamed t) then
    return true
  match v, tu with
  | .basic .untypedBool, .basic k => pure k.isBoolean
  | .basic .untypedNil, .basic k => pure (k == .unsafePointer)
  | .basic .untypedNil, .pointer _ | .basic .untypedNil, .slice _ | .basic .untypedNil, .map _ _
  | .basic .untypedNil, .func _ _ _ => pure true
  | .basic .untypedString, .basic k => pure k.isString
  | .basic k, .basic k' =>
    if k.isUntyped && k.isNumeric then pure k'.isNumeric else pure false
  | .basic k, _ => if k.isUntyped then unsupported "assignability of an untyped value" else pure false
  | _, _ => pure false

mutual
/-- `ctx.glangType` -/
def glangType : Ty → M Out.GoType
  | .basic k => match k.leanName, k.aliasName with
    | some n, some a => pure (.alias a (.basic n))
    | some n, none => pure (.basic n)
    | none, _ => unsupported "the type unsafe.Pointer or an untyped complex type"
  | .named "" "error" [] =>
    pure (.interface [.method "Error" (.mk [] false [.basic "string"])])
  | .named "" n _ => unsupported s!"the predeclared type {n}"
  | .named p n args => do pure (.named (p ++ "." ++ n) (← glangTypes args))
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
  | .struct [] => pure (.struct [])
  | .struct _ => unsupported "an unnamed struct type with fields"
  | .interface [] [] => pure (.interface [])
  | .interface _ _ => unsupported "an interface type with methods"
  | .tuple _ => nope "a tuple type as a value's type"
  | .unsupported w => unsupported w
termination_by structural x => x
def glangTypes : List Ty → M (List Out.GoType)
  | [] => pure []
  | t :: ts => do pure ((← glangType t) :: (← glangTypes ts))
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

/-- `λ: x₁ x₂ ..., body` as a value (`vLam`): `LamV x₁ (Lam x₂ ...)`, `LamV BAnon` if none. -/
def vLam (names : List String) (body : Expr) : Val :=
  match names with
  | [] => .lamV .anon body
  | x :: xs => .lamV (binder x) (xs.foldr (fun x e => .lam (binder x) e) body)

end Out

open Out (exnSeq seqE doE doSeq retE letE let1 instrApp load store allocZero)

def liftE {α : Type} (x : Except String α) : M α := fun _ => x

/-! ## Expressions -/

/-- `handleImplicitConversion`: `e` of type `from` used at type `to` (`none` for `_`). -/
def implicitConversion (from_ : Ty) (to : Option Ty) (e : Out.Expr) : M Out.Expr := do
  let some to := to | return e
  if identical from_ to then return e
  if !isTypeParam from_ && identical (← underlying from_) (← underlying to) then return e
  pure (Out.convert (← glangType from_) (← glangType to) e)

/-- `constantLiteral`: the constant `v` of type `t`. -/
def constantLiteral (t : Ty) (v : ConstVal) : M Out.Expr := do
  match ← underlying t with
  | .basic k =>
    let int (mk : Int → Out.Lit) : M Out.Expr := match v with
      | .int z => pure (.lit (mk z))
      | .float n 1 => pure (.lit (mk n))  -- an integer-valued untyped float constant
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
      | _ => unsupported "a non-integer untyped constant"
    | _ => unsupported "a floating-point or complex constant"
  | _ => unsupported "a constant of a non-basic type"

/-- The value of a constant expression of info `i`, if `exprSpecial` translates it as a
constant before looking at its syntax (a floating-point constant). -/
def floatConstant? (i : Info) : M (Option Out.Expr) := do
  match i.val with
  | some v => match ← underlying i.ty with
    | .basic .float32 | .basic .float64 => some <$> constantLiteral i.ty v
    | _ => pure none
  | none => pure none

/-- `exprAddr` of an identifier: a local variable is its own address. -/
def identAddr (name : String) : Obj → M Out.Expr
  | .localVar _ => pure (.var name)
  | .pkgVar _ => unsupported "a package-level variable"
  | _ => unsupported "the address of an identifier that is not a variable"

/-- `functionNamed` -/
def function (name : String) (pkg : String) (targs : List Ty) : M Out.Expr := do
  let ctx ← read
  if pkg != ctx.pkg.path then nope "expected function ident to refer to local function"
  pure (.app (.instr (.funcResolve (pkg ++ "." ++ name) (← glangTypes targs))) .unit)

/-- `builtinIdent`: the predeclared function `n`, whose type at this use is `t`. -/
def builtinIdent (n : String) (t : Ty) : M Out.Expr := do
  let resolve (targs : List Out.GoType) : Out.Expr := .app (.instr (.funcResolve n targs)) .unit
  match n with
  | "append" | "len" | "cap" | "copy" | "delete" | "close" | "clear" =>
    match t with
    | .func (p :: _) _ _ => pure (resolve [← glangType p])
    | _ => nope s!"builtin {n} without parameters"
  | "panic" => pure (resolve [])
  | "min" | "max" =>
    match t with
    | .func ps@(p :: _) _ _ => do
      let ty ← glangType p
      pure (resolve (ps.map fun _ => ty))
    | _ => nope "min/max with no params"
  | "new" | "recover" => nope s!"{n} should be handled elsewhere"
  | _ => unsupported s!"builtin identifier {n}"

/-- `identExpr` of an identifier that is not a variable. -/
def identExpr (name : String) (obj : Obj) (i : Info) : M Out.Expr := do
  match obj with
  | .const "" _ (.bool b) => pure (.lit (.bool b))  -- true, false (`builtinIdent`)
  | .const _ _ _ => unsupported "a reference to a named constant"
  | .nil => pure (.val .untypedNil)
  | .func pkg targs => function name pkg targs
  | .builtin n => builtinIdent n i.ty
  | _ => let _ := i; unsupported s!"identifier {name}"

/-- `typeJoin` -/
def typeJoin (t1 t2 : Ty) : M Ty := do
  if ← assignableTo t1 t2 then pure t2
  else if ← assignableTo t2 t1 then pure t1
  else unsupported "comparison between non-assignable types"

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
  | _ => unsupported "shift count of a non-basic type"

/-- `binExpr`, after the translation of the operands `ex` and `ey` of types `xT` and
`yT`; `i` is the binary expression's info. -/
def binExprCore (op : Go.BinOp) (xT yT : Ty) (ex ey : Out.Expr) (i : Info) : M Out.Expr := do
  let compType ← if isShift op then pure xT else typeJoin xT yT
  match compType with
  | .basic .untypedInt | .basic .untypedRune | .basic .untypedString =>
    match i.val with
    | some v => return ← constantLiteral i.ty v
    | none => nope "untyped binary expression with no constant value"
  | _ => pure ()
  let y ← if isShift op then shiftCount yT ey else implicitConversion yT (some compType) ey
  let x ← implicitConversion xT (some compType) ex
  match op with
  | .land => pure (.ite x y (.lit (.bool false)))
  | .lor => pure (.ite x (.lit (.bool true)) y)
  | op => match binOp op with
    | some (o, neg) =>
      let e := instrApp (.goOp o (← glangType compType)) (.pair x y)
      pure (if neg then Out.notE e else e)
    | none => nope "binary operator"

/-- The signature of a callee of type `t`. -/
def signature (t : Ty) : M (List Ty × Bool × List Ty) := do
  match ← underlying t with
  | .func ps v rs => pure (ps, v, rs)
  | _ => nope "function should have signature type"

/-- `callExprPrelude` and `callArgs`, after the translation of the callee `f` and of the
arguments `args` (with their types `argTys`): bind the arguments, converted to the
parameters' types, to `$a0`, `$a1`, ..., and call `f` with them. With `firstParamTy`
(`append(s, t...)` and `copy`, whose second argument may be a string), each argument is
converted to the first parameter's type. -/
def callCore (fnTy : Ty) (f : Out.Expr) (args : List (Out.Expr × Ty)) (ellipsis : Bool)
    (firstParamTy : Bool := false) : M Out.Expr := do
  let (params, variadic, _) ← signature fnTy
  if variadic && !ellipsis then unsupported "a call of a variadic function"
  if args.length != params.length then
    unsupported "a call whose argument count is not its parameter count (multiple results)"
  let call : Out.Expr :=
    if params.isEmpty then .app f .unit
    else (List.range params.length).foldl (fun e i => .app e (.var ("$a" ++ natStr i))) f
  let mut e := call
  for i in (List.range params.length).reverse do
    let (a, t) := args.getD i (default, default)
    let paramTy := params.getD (if firstParamTy then 0 else i) default
    e := let1 ("$a" ++ natStr i) (← implicitConversion t (some paramTy) a) e
  pure e

/-- `ast.Unparen` -/
def Go.Expr.unparen : Go.Expr → Go.Expr
  | .paren x _ => x.unparen
  | e => e

/-- The literal 1 at a type of basic kind `k`, for `x++` (`incDecStmt`). -/
def one : BasicKind → Option Out.Lit
  | .uint64 | .int64 | .int | .uint => some (.w64 1)
  | .uint32 | .int32 => some (.w32 1)
  | .uint16 | .int16 => some (.w16 1)
  | .uint8 | .int8 => some (.w8 1)
  | _ => none

mutual
/-- `ctx.expr`: the value of `e`. An addressable expression is a load from its address
(`exprAddr`); another is translated by its syntax (`exprSpecial`). -/
def expr : Go.Expr → M Out.Expr
  | .ident n o i =>
    if i.mode == .variable then do pure (load (← glangType i.ty) (← identAddr n o))
    else do
      if let some e ← floatConstant? i then return e
      identExpr n o i
  | .basicLit i => do
    match i.val with
    | some v => constantLiteral i.ty v
    | none => nope "a literal with no value"
  | .paren x i =>
    if i.mode == .variable then do pure (load (← glangType i.ty) (← exprAddr x))
    else do
      if let some e ← floatConstant? i then return e
      expr x
  | .star x i => do pure (load (← glangType i.ty) (← expr x))
  | .unary op x i =>
    if i.mode == .variable then nope "addressable unary expression"
    else do
      if let some e ← floatConstant? i then return e
      match op with
      | .not => pure (Out.notE (← expr x))
      | .addr => exprAddr x
      | .arrow => unsupported "channel receive"
      | op =>
        let o : Out.UnOp := match op with
          | .neg => .neg | .pos => .pos | _ => .complement
        let e := instrApp (.goUnOp o (← glangType x.ty)) (← expr x)
        implicitConversion x.ty (some i.ty) e
  | .binary op x y i => do
    if let some e ← floatConstant? i then return e
    binExprCore op x.ty y.ty (← expr x) (← expr y) i
  | .call fn args ell i => do
    if let some e ← floatConstant? i then return e
    match fn.info.mode with
    | .typexpr =>
      -- `conversionExpr`
      match args with
      | [a] =>
        if isTypeParam fn.ty then unsupported "a conversion to a type parameter"
        implicitConversion a.ty (some fn.ty) (← expr a)
      | _ => nope "expect exactly one argument in a conversion"
    | _ =>
      if let some v := i.val then return ← constantLiteral i.ty v
      -- `maybeHandleSpecialBuiltin`
      match fn, fn.info.mode with
      | .ident "make" (.builtin _) _, .builtin | .ident "new" (.builtin _) _, .builtin
      | .ident "recover" (.builtin _) _, .builtin =>
        unsupported "make, new or recover"
      | .selector _ _ (.builtin _) _, .builtin => unsupported "unsafe.Add or unsafe.Slice"
      | _, _ =>
        -- `appendWithEllipsis` and `isCopy`
        let firstParamTy := match fn.unparen with
          | .ident "append" (.builtin _) _ => ell
          | .ident "copy" (.builtin _) _ => true
          | _ => false
        callCore fn.ty (← expr fn) (← exprsWithTypes args) ell firstParamTy
  | .selector _ sel obj i => do
    -- `selectorExpr` of a qualified identifier `pkg.sel`
    match obj with
    | .func pkg targs => pure (.app (.instr (.funcResolve (pkg ++ "." ++ sel) (← glangTypes targs))) .unit)
    | .const _ _ _ => match i.val with
      | some v => constantLiteral i.ty v
      | none => nope "a constant with no value"
    | .pkgVar _ => unsupported "a variable of another package"
    | _ => unsupported "a qualified identifier that is not a function or constant"
  | .typeExpr _ => nope "a type used as a value"
  | .unsupported w _ => unsupported w
termination_by structural x => x

/-- `exprAddr` -/
def exprAddr : Go.Expr → M Out.Expr
  | .paren x _ => exprAddr x
  | .ident n o _ => identAddr n o
  | .star x _ => expr x
  | _ => unsupported "address of this kind of expression"
termination_by structural x => x

def exprsWithTypes : List Go.Expr → M (List (Out.Expr × Ty))
  | [] => pure []
  | e :: es => do pure ((← expr e, e.ty) :: (← exprsWithTypes es))
termination_by structural x => x
end

/-! ## Statements -/

/-- The type of an assignment's left-hand side, `none` for `_` (`ctx.typeOf`). -/
def lhsType : Go.Expr → Option Ty
  | .ident "_" _ _ => none
  | e => some e.ty

/-- `assignFromTo`: store `rhs` to `lhs`, then `cont`. -/
def assignFromTo (lhs : Go.Expr) (lhsAddr : Out.Expr) (rhs : Out.Expr) (cont : Option Out.Expr) :
    M Out.Expr := do
  match lhs with
  | .ident "_" _ _ => pure (doSeq rhs cont)
  | _ => pure (doSeq (store (← glangType lhs.ty) lhsAddr rhs) cont)

/-- The variables a define statement (or `var` spec) declares, wrapped around `e` (the
`scope` of `defineStmt`): each new variable is allocated with its zero value. -/
def defineScope (lhs : List Go.Expr) (inner : Option Out.Expr) : M Out.Expr := do
  let mut e := inner
  for l in lhs do
    match l with
    | .ident n (.localVar true) i =>
      if n != "_" then
        e := some (← liftE (letE [n] (allocZero (← glangType i.ty)) e))
    | .ident _ _ _ => pure ()
    | _ => nope "defining a non-identifier"
  match e with
  | some r => pure r
  | none => nope "a declaration with nothing after it"

/-- An address of an assignment's left-hand side, if it needs one (not `_`). -/
def lhsAddrs : List Go.Expr → M (List Out.Expr)
  | [] => pure []
  | .ident "_" _ _ :: ls => do pure (.unit :: (← lhsAddrs ls))
  | l :: ls => do pure ((← exprAddr l) :: (← lhsAddrs ls))

/-- `assignStmtWith`, after the translation of the left-hand sides' addresses and of the
right-hand sides; `define` says whether to declare the new variables (`defineStmt`). -/
def assignCore (lhs rhs : List Go.Expr) (addrs : List Out.Expr) (rhsEs : List Out.Expr)
    (define : Bool) (cont : Option Out.Expr) : M Out.Expr := do
  let scope (e : Option Out.Expr) : M Out.Expr :=
    if define then defineScope lhs e
    else match e with
      | some e => pure e
      | none => nope "an assignment with nothing to assign"
  if rhs.isEmpty then return ← scope cont
  let multi := lhs.length > 1
  let n := lhs.length
  let mut stores := cont
  for i in (List.range n).reverse do
    let l := lhs.getD i default
    let isIdent := match l with
      | .ident _ _ _ => true
      | _ => false
    if isIdent || !multi then
      stores := some (← assignFromTo l (addrs.getD i default) (.var ("$r" ++ natStr i)) stores)
    else unsupported "an assignment of several values to non-variables"
  let inner ← scope stores
  let rhsTypes : List Ty := rhs.flatMap fun r => match r.ty with
    | .tuple ts => ts
    | t => [t]
  let (rhsVals, destructure) :=
    if rhs.length == n then (rhsEs, none)
    else ((List.range n).map (fun i => Out.Expr.var ("$ret" ++ natStr i)), rhsEs.head?)
  let mut e := inner
  for i in (List.range n).reverse do
    e := let1 ("$r" ++ natStr i)
      (← implicitConversion (rhsTypes.getD i default) (lhsType (lhs.getD i default))
        (rhsVals.getD i default)) e
  if let some v := destructure then
    e ← liftE (letE ((List.range n).map (fun i => "$ret" ++ natStr i)) v (some e))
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

mutual
/-- Variables of the expressions `es` that some node of them may let escape (`&`), or a
node Lean goose cannot inspect yet: a loop over such a variable needs a per-iteration copy
(`loopVarEscapes`), which Lean goose does not translate yet. -/
def Go.Expr.mayEscape : Go.Expr → Bool
  | .unary .addr _ _ | .unsupported _ _ => true
  | .paren x _ | .unary _ x _ | .star x _ | .selector x _ _ _ => x.mayEscape
  | .binary _ x y _ => x.mayEscape || y.mayEscape
  | .call f args _ _ => f.mayEscape || Go.Expr.mayEscapeList args
  | .ident _ _ _ | .basicLit _ | .typeExpr _ => false
def Go.Expr.mayEscapeList : List Go.Expr → Bool
  | [] => false
  | e :: es => e.mayEscape || Go.Expr.mayEscapeList es
end

mutual
def Go.Stmt.mayEscape : Go.Stmt → Bool
  | .expr x | .incDec x _ => x.mayEscape
  | .assign l r | .define l r | .varSpec l r => Go.Expr.mayEscapeList l || Go.Expr.mayEscapeList r
  | .assignOp _ l r => l.mayEscape || r.mayEscape
  | .ret rs => Go.Expr.mayEscapeList rs
  | .ifS i c t e => Go.Stmt.mayEscapeOpt i || c.mayEscape || Go.Stmt.mayEscapeList t ||
    Go.Stmt.mayEscapeOpt e
  | .forS i c p b => Go.Stmt.mayEscapeOpt i || Go.Expr.mayEscapeOpt c || Go.Stmt.mayEscapeOpt p ||
    Go.Stmt.mayEscapeList b
  | .block ss | .varDecl ss => Go.Stmt.mayEscapeList ss
  | .brk | .cont => false
  | .unsupported _ => true
def Go.Stmt.mayEscapeList : List Go.Stmt → Bool
  | [] => false
  | s :: ss => s.mayEscape || Go.Stmt.mayEscapeList ss
def Go.Stmt.mayEscapeOpt : Option Go.Stmt → Bool
  | none => false
  | some s => s.mayEscape
def Go.Expr.mayEscapeOpt : Option Go.Expr → Bool
  | none => false
  | some e => e.mayEscape
end

mutual
/-- `ctx.stmt s cont`: `s`, then `cont` (`none`: `s` ends a block). -/
def stmt : Go.Stmt → Option Out.Expr → M Out.Expr
  | .expr x, cont => do pure (doSeq (← expr x) cont)
  | .ret rs, cont => do returnCore (← exprsWithTypes rs) cont
  | .ifS init cond thn els, cont => do
    let elseE ← match els with
      | none => pure (doE .unit)
      | some s => stmt s none
    let ife : Out.Expr :=
      .ite (← implicitConversion cond.ty (some (.basic .bool)) (← expr cond))
        (← stmts thn none) elseE
    let ife ← match init with
      | none => pure ife
      | some s => stmt s (some ife)
    pure (seqE ife cont)
  | .forS init cond post body, cont => do
    match init with
    | some (.define _ _) =>
      if Go.Expr.mayEscapeOpt cond || Go.Stmt.mayEscapeOpt post || Go.Stmt.mayEscapeList body then
        unsupported "a loop variable that may escape"
    | _ => pure ()
    let condE ← match cond with
      | none => pure (.lit (.bool true))
      | some c => expr c
    let postE ← match post with
      | none => pure .unit
      | some s => stmt s none
    let e := Out.forLoop condE (← stmts body none) postE
    let e ← match init with
      | none => pure e
      | some s => stmt s (some e)
    pure (seqE e cont)
  | .block ss, cont => stmts ss cont
  | .assign lhs rhs, cont => do
    assignCore lhs rhs (← lhsAddrs lhs) ((← exprsWithTypes rhs).map (·.1)) false cont
  | .define lhs rhs, cont => do
    -- the new variables are not in scope in the right-hand sides; an existing one's address
    -- is its name, as is a new one's
    assignCore lhs rhs (← lhsAddrs lhs) ((← exprsWithTypes rhs).map (·.1)) true cont
  | .varSpec names values, cont => do
    assignCore names values (← lhsAddrs names) ((← exprsWithTypes values).map (·.1)) true cont
  | .varDecl specs, cont => varSpecs specs cont
  | .assignOp op lhs rhs, cont => do
    let r ← binExprCore op lhs.ty rhs.ty (← expr lhs) (← expr rhs) default
    assignFromTo lhs (← exprAddr lhs) r cont
  | .incDec x inc, cont => do
    let t ← glangType x.ty
    let y ← match ← underlying x.ty with
      | .basic k => match one k with
        | some l => pure (Out.Expr.lit l)
        | none => unsupported "inc or dec statement with unsupported type"
      | _ => unsupported "inc or dec statement with unsupported type"
    let o : Out.Op := if inc then .plus else .sub
    assignFromTo x (← exprAddr x) (instrApp (.goOp o t) (.pair (← expr x) y)) cont
  | .brk, cont => pure (seqE (.app (.prim .doBreak) .unit) cont)
  | .cont, cont => pure (seqE (.app (.prim .doContinue) .unit) cont)
  | .unsupported w, _ => unsupported w
termination_by structural x _ => x

/-- `stmtList`: the statements `ss`, then `cont`. -/
def stmts : List Go.Stmt → Option Out.Expr → M Out.Expr
  | [], none => pure (doE .unit)
  | [], some k => pure k
  | s :: ss, cont => do
    -- every statement but the last is followed by the rest; the last by nothing, and the
    -- whole list by `cont`
    let e ← stmt s (← stmtsSeq ss)
    pure (seqE e cont)
termination_by structural x _ => x

/-- The statements `ss` with nothing after them, `none` if there are none. -/
def stmtsSeq : List Go.Stmt → M (Option Out.Expr)
  | [] => pure none
  | s :: ss => do pure (some (← stmt s (← stmtsSeq ss)))
termination_by structural x => x

/-- `varDeclStmt` of `var`: each spec wraps the ones before it (as goose does). -/
def varSpecs : List Go.Stmt → Option Out.Expr → M Out.Expr
  | [], some k => pure k
  | [], none => nope "an empty var declaration ending a block"
  | s :: ss, cont => do varSpecs ss (some (← stmt s cont))
termination_by structural x _ => x
end

/-! ## Declarations -/

/-- `wrapFuncBody`: run `body` with `exceptionDo`, with each result allocated around it,
and return the results' values. -/
def wrapFuncBody (body : Out.Expr) (results : List Go.Param) : M Out.Expr := do
  let body := Out.Expr.app (.prim .exceptionDo) body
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

/-- `funcDecl` of a function without a receiver. -/
def funcDecl (d : Go.FuncDecl) : M Out.Func := do
  let some bodyStmts := d.body | unsupported "external function"
  withReader (fun c => { c with results := d.results }) do
    let mut body ← stmts bodyStmts none
    for p in d.params do
      if p.name != "_" && p.name != "" then
        body := let1 p.name (instrApp (.alloc (← glangType p.ty)) (.var p.name)) body
    let wrapped ← wrapFuncBody body d.results
    let names := d.params.map fun p => if p.name == "" then "_" else p.name
    pure { name := d.name, typeParams := d.typeParams, impl := Out.vLam names wrapped }

/-- The translation of a package: each function Lean goose translates, and, for each one it
does not, its name and why. -/
structure Result where
  pkg : Out.Package
  failures : List (String × String)

/-- Lean goose. So far it translates the functions without receivers of a package (no
types, methods, constants, variables or initialization). -/
def translate (pkg : Go.Package) : Result := Id.run do
  let ctx : Ctx := { pkg }
  let mut funcs := []
  let mut failures := []
  for d in pkg.decls do
    match d with
    | .func f =>
      match (funcDecl f).run ctx with
      | .ok o => funcs := funcs ++ [o]
      | .error e => failures := failures ++ [(f.name, e)]
    | .unsupported w _ => failures := failures ++ [("", w)]
  pure { pkg := { path := pkg.path, funcs }, failures }

end Perennial.Goose

namespace Perennial.Goose

/-- Lean goose's translation of the function `name` of `pkg` alone. -/
def translateFunc (pkg : Go.Package) (name : String) : Except String Out.Func :=
  match pkg.decls.find? (fun | .func f => f.name == name | _ => false) with
  | some (.func f) => (funcDecl f).run { pkg }
  | _ => throw s!"no function {name}"

end Perennial.Goose

namespace Perennial.Goose

/-- Lean goose on a whole package: its translation, or why some declaration is not
translated. So far a package must consist of functions without receivers (and imports). -/
def translatePackage (pkg : Go.Package) : Except String Out.Package := do
  let r := translate pkg
  match r.failures with
  | [] => pure { r.pkg with
      name := pkg.name
      imports := pkg.imports.map fun i => { path := i.path, name := i.name } }
  | (n, e) :: _ => throw s!"{n}: {e}"

end Perennial.Goose
