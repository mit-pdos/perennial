/-
Shared definitions of the proofs of `fmt`'s print path (print.go, format.go), translated from Go:
what the spec of `Sprintf` says (a format made of `Piece`s, the arguments as `Arg`s, the output
`Out`), and the resources its proofs pass around (a printer's buffer, its `fmt`, the printer).

The verified subset: literal text, `%%`, and `%d %v %x` of an integer (also `%0Nd %0Nv %0Nx`, and
`%.Pd %.Pv %.Px %.PX`), `%v %t` of a bool, `%v` of `nil`, `%s %v %x %q` of a string and of a value
with an `Error()` or `String()` method, `%s %v %d %x` of a `[]byte`, with exactly one argument per
directive; named types whose underlying type is `bool`, an integer type or `string` (without
`Formatter`, `error` or `Stringer`) are also supported through `printValue`, and so is `%v` of a
struct, a slice or a map made of such values (or of values with an `Error()` or `String()` method,
below the top), and of a non-nil pointer to one at the top (`Tree`, `HoldsTree`); `%+v` is
supported wherever `%v` is but for a `[]byte`. Everything else (other verbs or flags, a width with a
precision, a precision of anything but an integer, argument indices, `%T`, `%p`, floats, extra or
missing arguments, and `%v` of nil or nested pointers, arrays, channels and functions) is outside
the precondition: the translated code is stuck there or not verified.
-/
module

public import Perennial.Proof.fmt.Base
public import Perennial.Proof.fmt.ValueTree

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

namespace fmt

/-! ## The format and the arguments -/

/-- The bytes of the verbs: `d` is `W8 100`, `s` `W8 115`, `v` `W8 118`, `x` `W8 120`, `q`
`W8 113`, `t` `W8 116`, `X` `W8 88`; `%` is `W8 37`, `0` `W8 48`, `.` `W8 46`. -/
abbrev verb_d : w8 := W8 100
abbrev verb_s : w8 := W8 115
abbrev verb_v : w8 := W8 118
abbrev verb_x : w8 := W8 120
abbrev verb_q : w8 := W8 113
abbrev verb_t : w8 := W8 116
abbrev verb_X : w8 := W8 88

/-- A piece of a format string in the verified subset. -/
inductive Piece where
  /-- Literal bytes, copied (none of them a `%`, `Fits`). -/
  | lit (s : GoString)
  /-- `%%`, which writes `%`. -/
  | percent
  /-- `%` and the verb `verb`, or, with `zw = some N`, `%0N` and the verb: zero padding to the
  width `N` (written in decimal, `1 ≤ N ≤ 10^6`, `Fits`). -/
  | dir (zw : Option Nat) (verb : w8)
  /-- `%+v`: as `%v`, with the names of the fields of structs. -/
  | plusv
  /-- `%.P` and the verb: the precision `P` (written in decimal, `P ≤ 10^6`, `Fits`). -/
  | prec (p : Nat) (verb : w8)

/-- The bytes of a piece in the format string. -/
def Piece.encode : Piece → GoString
  | .lit s => s
  | .percent => [W8 37, W8 37]
  | .dir none v => [W8 37, v]
  | .dir (some n) v => W8 37 :: W8 48 :: (decimalNat n ++ [v])
  | .plusv => [W8 37, W8 43, verb_v]
  | .prec p v => W8 37 :: W8 46 :: (decimalNat p ++ [v])

/-- The format string made of the pieces `ps`. -/
def encode (ps : List Piece) : GoString := ps.flatMap Piece.encode

/-- An argument of `Sprintf` in the verified subset, as Go's `printArg` sees it (`isArg` says
which Go values these are). -/
inductive Arg where
  /-- `nil`. -/
  | nil
  /-- A `bool` or named bool type without formatting methods. -/
  | bool (b : Bool)
  /-- A value of a predeclared or named integer type (without formatting methods), as an integer. -/
  | int (z : Int)
  /-- A `string` or named string type without formatting methods. -/
  | str (s : GoString)
  /-- A `[]byte` holding `bs`, lent at the fraction `dq`. -/
  | bytes (bs : GoString) (dq : DFrac)
  /-- A value whose `Error()` (or, if it is not an `error`, whose `String()`) Go calls, which
  returns some string `s` with `P s`. -/
  | method (P : GoString → Prop)
  /-- A value `fmt` prints by reflection, of a type without formatting methods: a struct, a slice or a
  map of printable values (`HoldsTree`), a pointer to one, or a named boolean, integer or string.
  `lent` is the assertion that holds what the printing reads, the contents of the maps and slices in
  it, lent as a `[]byte`'s contents
  are (with the ghost functors it is over, which an `Arg` does not otherwise mention). -/
  | tree (t : Tree) (lent : Σ GF : BundledGFunctors, IProp GF)

/-- The width of `%0N` is between 1 and `10^6` (Go's `parsenum` gives up on more digits). -/
def ZeroWidthOk : Option Nat → Prop
  | none => True
  | some n => 1 ≤ n ∧ n ≤ 1000000

/-- The directive `%verb` (`zw = none`) or `%0Nverb` (`zw = some N`) of the argument `a` is in
the verified subset. `%x` of fewer than `2^62` bytes: `fmtSbx` computes the width `2 * length` in
an `int`, and writes nothing if that wraps. -/
def DirOk : Option Nat → w8 → Arg → Prop
  | zw, v, .int _ => (v = verb_d ∨ v = verb_v ∨ v = verb_x) ∧ ZeroWidthOk zw
  | none, v, .nil => v = verb_v
  | none, v, .bool _ => v = verb_v ∨ v = verb_t
  | none, v, .str s => v = verb_s ∨ v = verb_v ∨ (v = verb_x ∧ s.length < 2 ^ 62) ∨ v = verb_q
  | none, v, .bytes bs _ =>
    v = verb_s ∨ v = verb_v ∨ v = verb_d ∨ (v = verb_x ∧ bs.length < 2 ^ 62)
  | none, v, .method P =>
    v = verb_s ∨ v = verb_v ∨ (v = verb_x ∧ ∀ s, P s → s.length < 2 ^ 62) ∨ v = verb_q
  | none, v, .tree _ _ => v = verb_v
  | some _, _, _ => False

/-- The directive `%+v` (`v = verb_v`) of the argument `a` is in the verified subset: not of a
`[]byte`. -/
def PlusOk (v : w8) : Arg → Prop
  | .bytes _ _ => False
  | _ => v = verb_v

/-- The directive `%.Pverb` of the argument `a` is in the verified subset: an integer under `d`,
`v`, `x` or `X`, the precision at most `10^6` (Go's `parsenum` gives up on more digits). -/
def PrecOk (p : Nat) (v : w8) : Arg → Prop
  | .int _ => (v = verb_d ∨ v = verb_v ∨ v = verb_x ∨ v = verb_X) ∧ p ≤ 1000000
  | _ => False

/-- The pieces `ps` and the arguments `as` are in the verified subset: no literal contains a `%`,
each directive takes the next argument and is `DirOk` (`PlusOk`, `PrecOk`) of it, and every argument is used. -/
inductive Fits : List Piece → List Arg → Prop
  | nil : Fits [] []
  | lit (s : GoString) (ps : List Piece) (args : List Arg) :
      W8 37 ∉ s → Fits ps args → Fits (.lit s :: ps) args
  | percent (ps : List Piece) (args : List Arg) : Fits ps args → Fits (.percent :: ps) args
  | dir (zw : Option Nat) (v : w8) (a : Arg) (ps : List Piece) (args : List Arg) :
      DirOk zw v a → Fits ps args → Fits (.dir zw v :: ps) (a :: args)
  | plusv (a : Arg) (ps : List Piece) (args : List Arg) :
      PlusOk verb_v a → Fits ps args → Fits (.plusv :: ps) (a :: args)
  | prec (p : Nat) (v : w8) (a : Arg) (ps : List Piece) (args : List Arg) :
      PrecOk p v a → Fits ps args → Fits (.prec p v :: ps) (a :: args)

/-! ## The output -/

/-- What `%0Nx` writes for `N = w` (`%x` for `w = 0`): the lowercase hexadecimal of `z`, with
leading zeros up to width `w`, the sign of a negative `z` before the zeros. -/
def hexPad (w : Nat) (z : Int) : GoString :=
  if z < 0 then W8 45 :: padZeros (w - 1) (hexNat z.natAbs)
  else padZeros w (hexNat z.natAbs)

/-- What `fmtInteger` writes in base `base` (10 or 16, lowercase digits) for the width `w` of
zero padding (0 for none): `decimalPad w z` or `hexPad w z`. -/
def intOut (base : Nat) (w : Nat) (z : Int) : GoString :=
  if base = 16 then hexPad w z else decimalPad w z

/-- What `fmtInteger` writes for the precision `p` (`%.Pd`): the digits of `z` in base `base`
(`digitsIn`) with leading zeros up to `p` digits, the sign of a negative `z` before them; nothing
for `z = 0` at precision 0. -/
def precPad (base : Nat) (upper : Bool) (p : Nat) (z : Int) : GoString :=
  if p = 0 ∧ z = 0 then []
  else if z < 0 then W8 45 :: padZeros p (digitsIn base upper z.natAbs)
  else padZeros p (digitsIn base upper z.natAbs)

/-- The base `fmtInteger` formats the integer verb `v` in: 16 for `x` and `X`, 10 otherwise. -/
def verbBase (v : w8) : Nat := if v = verb_x ∨ v = verb_X then 16 else 10

/-- The digits `fmt` takes for hexadecimal: `ldigits` (`upper` false) or `udigits`. -/
def hexDigits (upper : Bool) : GoString :=
  if upper then go!"0123456789ABCDEFX" else go!"0123456789abcdefx"

/-- `<nil>`. -/
def nilAngle : GoString := go!"<nil>"

/-- `DirOut zw verb a out`: Go writes `out` for the directive (`%verb`, or `%0Nverb` for
`zw = some N`) of the argument `a`. -/
inductive DirOut : Option Nat → w8 → Arg → GoString → Prop
  | nil_v : DirOut none verb_v .nil nilAngle
  | bool_v (b : Bool) : DirOut none verb_v (.bool b) (if b then go!"true" else go!"false")
  | bool_t (b : Bool) : DirOut none verb_t (.bool b) (if b then go!"true" else go!"false")
  | int_d (zw : Option Nat) (z : Int) : DirOut zw verb_d (.int z) (decimalPad (zw.getD 0) z)
  | int_v (zw : Option Nat) (z : Int) : DirOut zw verb_v (.int z) (decimalPad (zw.getD 0) z)
  | int_x (zw : Option Nat) (z : Int) : DirOut zw verb_x (.int z) (hexPad (zw.getD 0) z)
  | str_s (s : GoString) : DirOut none verb_s (.str s) s
  | str_v (s : GoString) : DirOut none verb_v (.str s) s
  | str_x (s : GoString) : DirOut none verb_x (.str s) (bytesHex false s)
  /-- `%q` writes `s` double-quoted as a Go literal (`strconv.Quote`), of which `strconv`'s spec
  says nothing more: any string. -/
  | str_q (s o : GoString) : DirOut none verb_q (.str s) o
  | bytes_s (bs : GoString) (dq : DFrac) : DirOut none verb_s (.bytes bs dq) bs
  | bytes_v (bs : GoString) (dq : DFrac) : DirOut none verb_v (.bytes bs dq) (bytesDec bs)
  | bytes_d (bs : GoString) (dq : DFrac) : DirOut none verb_d (.bytes bs dq) (bytesDec bs)
  | bytes_x (bs : GoString) (dq : DFrac) : DirOut none verb_x (.bytes bs dq) (bytesHex false bs)
  | method_s (P : GoString → Prop) (s : GoString) : P s → DirOut none verb_s (.method P) s
  | method_v (P : GoString → Prop) (s : GoString) : P s → DirOut none verb_v (.method P) s
  | method_x (P : GoString → Prop) (s : GoString) :
      P s → DirOut none verb_x (.method P) (bytesHex false s)
  /-- `%q` of the method's result `s`: as `str_q`, any string. -/
  | method_q (P : GoString → Prop) (s o : GoString) : P s → DirOut none verb_q (.method P) o
  | tree_v (t : Tree) (lent : Σ GF : BundledGFunctors, IProp GF) :
      DirOut none verb_v (.tree t lent) t.text

/-- What `pp.fmtString` writes for the verb `verb` (`s`, `v`, `x` or `q`, without flags) of the
string `s`: `s` itself (`s`, `v`), its hexadecimal (`x`), or, for `q`, any string (`DirOut.str_q`). -/
def StrOut (verb : w8) (s o : GoString) : Prop :=
  verb = verb_q ∨ o = if verb = verb_x then bytesHex false s else s

/-- `PlusOut verb a out`: Go writes `out` for the directive `%+v` (`verb = verb_v`) of the argument
`a`: what it does for `%v`, but for the names of a struct's fields (`Tree.textV true`). (Go turns the
`+` of `%+v` into `plusV`: an integer gets no `+`.) -/
inductive PlusOut : w8 → Arg → GoString → Prop
  | nil : PlusOut verb_v .nil nilAngle
  | bool (b : Bool) : PlusOut verb_v (.bool b) (if b then go!"true" else go!"false")
  | int (z : Int) : PlusOut verb_v (.int z) (decimalPad 0 z)
  | str (s : GoString) : PlusOut verb_v (.str s) s
  | method (P : GoString → Prop) (s : GoString) : P s → PlusOut verb_v (.method P) s
  | tree (t : Tree) (lent : Σ GF : BundledGFunctors, IProp GF) :
      PlusOut verb_v (.tree t lent) (t.textV true)

/-- `PrecOut p verb a out`: Go writes `out` for the directive `%.Pverb` of the argument `a`. -/
inductive PrecOut : Nat → w8 → Arg → GoString → Prop
  | int (p : Nat) (v : w8) (z : Int) :
      PrecOut p v (.int z) (precPad (verbBase v) (decide (v = verb_X)) p z)

/-- `Out ps as out`: `Sprintf(encode ps, as...)` returns `out` (given `Fits ps as`): the pieces'
outputs in order, a directive's from the next argument. -/
inductive Out : List Piece → List Arg → GoString → Prop
  | nil : Out [] [] []
  | lit (s : GoString) (ps : List Piece) (args : List Arg) (out : GoString) :
      Out ps args out → Out (.lit s :: ps) args (s ++ out)
  | percent (ps : List Piece) (args : List Arg) (out : GoString) :
      Out ps args out → Out (.percent :: ps) args (W8 37 :: out)
  | dir (zw : Option Nat) (v : w8) (a : Arg) (o : GoString) (ps : List Piece) (args : List Arg)
      (out : GoString) :
      DirOut zw v a o → Out ps args out → Out (.dir zw v :: ps) (a :: args) (o ++ out)
  | plusv (a : Arg) (o : GoString) (ps : List Piece) (args : List Arg) (out : GoString) :
      PlusOut verb_v a o → Out ps args out → Out (.plusv :: ps) (a :: args) (o ++ out)
  | prec (p : Nat) (v : w8) (a : Arg) (o : GoString) (ps : List Piece) (args : List Arg)
      (out : GoString) :
      PrecOut p v a o → Out ps args out → Out (.prec p v :: ps) (a :: args) (o ++ out)

/-! ## `parsenum` -/

/-- The loop of `parsenum(s, start, e)` from index `i`, with the number `num` read so far
(`isnum`: a digit was read): it reads decimal digits before `e`, giving up (`(0, false, e)`) at a
digit once the number is above `10^6` (`tooLarge`). The number, whether there was one, and the
index after it. -/
def parsenumLoop (s : GoString) (e : Nat) (i num : Nat) (isnum : Bool) : Nat × Bool × Nat :=
  if i < e then
    match s[i]? with
    | some c =>
      if 48 ≤ uint.nat c ∧ uint.nat c ≤ 57 then
        if 1000000 < num then (0, false, e)
        else parsenumLoop s e (i + 1) (num * 10 + (uint.nat c - 48)) true
      else (num, isnum, i)
    | none => (num, isnum, i)
  else (num, isnum, i)
termination_by e - i

/-- What `parsenum(s, start, e)` returns. -/
def parsenumSpec (s : GoString) (start e : Nat) : Nat × Bool × Nat :=
  if e ≤ start then (0, false, e) else parsenumLoop s e start 0 false

/-! ## Which Go values the arguments are -/

section args
variable [GooseExts] [GoLocalContext] [GoGlobalContext] [GoSemanticsFunctions]

/-- `NoMethodType t`: `t` is not in `printArg`'s type switch, is not `layoutModelled`, and
implements none of `Formatter`, `error` or `Stringer`, so `handleMethods` returns `false` (for
`sharpV = false`) and `printArg` falls through to `printValue(reflect.ValueOf(arg), verb, 0)`. -/
def NoMethodType (t : go.GoType) : Prop :=
  ¬ SwitchType t ∧ go.layoutModelled t = false ∧
  go.typeSetContains t Formatter.ty = false ∧
  go.typeSetContains t go.error = false ∧
  go.typeSetContains t Stringer.ty = false

/-- `BoolArg x b`: `x` holds `b`, of `bool` or a named bool type without formatting methods. -/
inductive BoolArg : GoInterface → Bool → Prop
  | bool (b : Bool) : BoolArg (interface.mkOk go.bool #b) b
  | named (t : go.GoType) [t ↓u go.bool] (b : Bool) : NoMethodType t → BoolArg (interface.mkOk t #b) b

/-- `StrArg x s`: `x` holds `s`, of `string` or a named string type without formatting methods. -/
inductive StrArg : GoInterface → GoString → Prop
  | str (s : GoString) : StrArg (interface.mkOk go.string #s) s
  | named (t : go.GoType) [t ↓u go.string] (s : GoString) :
      NoMethodType t → StrArg (interface.mkOk t #s) s

/-- `IntArg x z`: `x` holds the integer `z`, of one of Go's predeclared integer types (signed for
`int`, ..., `int8`; unsigned for `uint`, ..., `uint8`, `uintptr`) or a named integer type without
formatting methods (`NoMethodType`, formatted via `printValue`). -/
inductive IntArg : GoInterface → Int → Prop
  | int (n : w64) : IntArg (interface.mkOk go.int #n) (sint.Z n)
  | int64 (n : w64) : IntArg (interface.mkOk go.int64 #n) (sint.Z n)
  | int32 (n : w32) : IntArg (interface.mkOk go.int32 #n) (sint.Z n)
  | int16 (n : w16) : IntArg (interface.mkOk go.int16 #n) (sint.Z n)
  | int8 (n : w8) : IntArg (interface.mkOk go.int8 #n) (sint.Z n)
  | uint (n : w64) : IntArg (interface.mkOk go.uint #n) (uint.Z n)
  | uint64 (n : w64) : IntArg (interface.mkOk go.uint64 #n) (uint.Z n)
  | uint32 (n : w32) : IntArg (interface.mkOk go.uint32 #n) (uint.Z n)
  | uint16 (n : w16) : IntArg (interface.mkOk go.uint16 #n) (uint.Z n)
  | uint8 (n : w8) : IntArg (interface.mkOk go.uint8 #n) (uint.Z n)
  | uintptr (n : w64) : IntArg (interface.mkOk go.uintptr #n) (uint.Z n)
  | named_int (t : go.GoType) [t ↓u go.int] (n : w64) :
      NoMethodType t → IntArg (interface.mkOk t #n) (sint.Z n)
  | named_int64 (t : go.GoType) [t ↓u go.int64] (n : w64) :
      NoMethodType t → IntArg (interface.mkOk t #n) (sint.Z n)
  | named_int32 (t : go.GoType) [t ↓u go.int32] (n : w32) :
      NoMethodType t → IntArg (interface.mkOk t #n) (sint.Z n)
  | named_int16 (t : go.GoType) [t ↓u go.int16] (n : w16) :
      NoMethodType t → IntArg (interface.mkOk t #n) (sint.Z n)
  | named_int8 (t : go.GoType) [t ↓u go.int8] (n : w8) :
      NoMethodType t → IntArg (interface.mkOk t #n) (sint.Z n)
  | named_uint (t : go.GoType) [t ↓u go.uint] (n : w64) :
      NoMethodType t → IntArg (interface.mkOk t #n) (uint.Z n)
  | named_uint64 (t : go.GoType) [t ↓u go.uint64] (n : w64) :
      NoMethodType t → IntArg (interface.mkOk t #n) (uint.Z n)
  | named_uint32 (t : go.GoType) [t ↓u go.uint32] (n : w32) :
      NoMethodType t → IntArg (interface.mkOk t #n) (uint.Z n)
  | named_uint16 (t : go.GoType) [t ↓u go.uint16] (n : w16) :
      NoMethodType t → IntArg (interface.mkOk t #n) (uint.Z n)
  | named_uint8 (t : go.GoType) [t ↓u go.uint8] (n : w8) :
      NoMethodType t → IntArg (interface.mkOk t #n) (uint.Z n)
  | named_uintptr (t : go.GoType) [t ↓u go.uintptr] (n : w64) :
      NoMethodType t → IntArg (interface.mkOk t #n) (uint.Z n)

end args

section iprops
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- The Go value `x` is the argument `a`: what `Sprintf` needs of it (a `[]byte`'s contents, the
spec of a method it calls, the contents of the maps in a value it prints by reflection). -/
def isArg (x : GoInterface) : Arg → IProp GF
  | .nil => iprop(⌜x = interface.nil⌝)
  | .bool b => iprop(⌜BoolArg x b⌝)
  | .int z => iprop(⌜IntArg x z⌝)
  | .str s => iprop(⌜StrArg x s⌝)
  | .bytes bs dq => iprop(∃ sl : GoSlice,
      ⌜x = interface.mkOk (go.GoType.SliceType go.byte) #sl⌝ ∗ sl ↦*{dq} bs)
  | .method P => iprop(∃ (ii : GoInterfaceOk) (m : GoString),
      ⌜x = interface.ok ii ∧ MethodArg ii m⌝ ∗ methodSpec ii m P)
  | .tree t lent => iprop(∃ (T : go.GoType) (X : GoVal (GF := GF) T) (R : IProp GF),
      ⌜x = interface.mkOk T #X.x ∧ NoMethodType T ∧
        go.isInterfaceType (_root_.Perennial.underlying T) = false ∧ t.At 0 ∧
        HoldsTree (W64 0) T X t R ∧ lent = ⟨GF, R⟩⌝ ∗ R)

/-! ## The printer -/

/-- The buffer at `b` (a `*buffer`: a printer's field `buf`, which its `fmt.buf` points to)
holds the bytes `bs`, and owns its backing array's capacity. -/
def bufferOwn (b : Loc) (bs : GoString) : IProp GF :=
  iprop(∃ sl : GoSlice, b ↦ (sl : buffer) ∗ sl ↦* bs ∗ ownSliceCap w8 sl (DFrac.own 1))

/-- The `fmt` at `f` writes to the buffer at `b`, with the flags `F`, the width `wid` and the
precision `prec`: its fields but `intbuf` (`intbufOwn`), which `fmtInteger` formats into while
it calls `pad` on a slice of it. -/
def fmtOwn (f b : Loc) (F : fmtFlags) (wid prec : w64) : IProp GF :=
  iprop(f.[fmt.fmt, go!"buf"] ↦ b ∗ f.[fmt.fmt, go!"fmtFlags"] ↦ F ∗
    f.[fmt.fmt, go!"wid"] ↦ wid ∗ f.[fmt.fmt, go!"prec"] ↦ prec)

/-- The scratch array `intbuf` of the `fmt` at `f`, holding anything. -/
def intbufOwn (f : Loc) : IProp GF :=
  iprop(∃ ib : GoArray w8 68, f.[fmt.fmt, go!"intbuf"] ↦ ib)

/-- The flags `doPrintf` sets for `%v` (none) or, if `plus`, for `%+v` (`plusV`: `printValue` writes
the names of a struct's fields). -/
abbrev vFlags (plus : Bool) : fmtFlags :=
  { widPresent' := false, precPresent' := false, minus' := false, plus' := false, sharp' := false,
    space' := false, zero' := false, plusV' := plus, sharpV' := false }

/-- No flag set (`clearflags`). -/
abbrev noFlags : fmtFlags := vFlags false

/-- The flags of the directive `%verb` (`zw = none`) or `%0Nverb` (`zw = some N`) when `doPrintf`
calls `printArg`: `zero` and `widPresent` for `%0N`; `sharpV` and `plusV` (set for `%v` from
`sharp` and `plus`) false. -/
def dirFlags : Option Nat → fmtFlags
  | none => noFlags
  | some _ => { noFlags with widPresent' := true, zero' := true }

/-- The width of the directive `%verb` (`zw = none`: 0) or `%0Nverb` (`N`). -/
def dirWid (zw : Option Nat) : w64 := W64 (zw.getD 0)

/-- What a directive of the verified subset puts between the `%` and the verb: nothing or a zero
width (`width zw`: `%verb`, `%0Nverb`, `Piece.dir`), the `+` of `%+v` (`plusV`, `Piece.plusv`), or a precision (`prec p`: `%.Pverb`,
`Piece.prec`). -/
inductive Mod where
  | width (zw : Option Nat)
  | plusV
  | prec (p : Nat)

/-- The flags `doPrintf` sets for the directive when it calls `printArg`: `dirFlags` for a width,
`plusV` alone for `%+v`,
`precPresent` alone for a precision. -/
def Mod.flags : Mod → fmtFlags
  | .width zw => dirFlags zw
  | .plusV => vFlags true
  | .prec _ => { noFlags with precPresent' := true }

/-- The width `doPrintf` sets for the directive (`parsenum` gives 0 when there is none). -/
def Mod.wid : Mod → w64
  | .width zw => dirWid zw
  | .plusV | .prec _ => W64 0

/-- The precision `doPrintf` sets for the directive (0 when there is none). -/
def Mod.precW : Mod → w64
  | .width _ | .plusV => W64 0
  | .prec p => W64 p

/-- The directive is in the verified subset (`DirOk`, `PlusOk`, `PrecOk`). -/
def Mod.Ok : Mod → w8 → Arg → Prop
  | .width zw => DirOk zw
  | .plusV => PlusOk
  | .prec p => PrecOk p

/-- What Go writes for the directive (`DirOut`, `PlusOut`, `PrecOut`). -/
def Mod.Out : Mod → w8 → Arg → GoString → Prop
  | .width zw => DirOut zw
  | .plusV => PlusOut
  | .prec p => PrecOut p

/-- The integer directives of the verified subset: `%d %v %x`, zero-padded to a width of at most
`10^6`, or `%d %v %x %X` with a precision of at most `10^6`. -/
def Mod.IntOk : Mod → w8 → Prop
  | .width zw, v => (v = verb_d ∨ v = verb_v ∨ v = verb_x) ∧ ZeroWidthOk zw
  | .plusV, v => v = verb_v
  | .prec p, v => (v = verb_d ∨ v = verb_v ∨ v = verb_x ∨ v = verb_X) ∧ p ≤ 1000000

/-- What Go writes for the integer directive of `z` (`Mod.IntOk`). -/
def Mod.intOut : Mod → w8 → Int → GoString
  | .width zw, v, z => widthPad (verbBase v) (decide (v = verb_X)) (zw.getD 0) z
  | .plusV, _, z => decimalPad 0 z
  | .prec p, v, z => precPad (verbBase v) (decide (v = verb_X)) p z

/-- The printer at `p` (a `*pp` that `newPrinter` returned), its field `arg` holding `x`, its
buffer holding `bs`, its `fmt` the flags `F`, width `wid` and precision `prec`: the struct's
fields, with `panicking`, `erroring` and `wrapErrs` false, and the backing array of
`wrappedErrs`. -/
def isPrinterA (p : Loc) (x : GoInterface) (bs : GoString) (F : fmtFlags) (wid prec : w64) :
    IProp GF :=
  iprop(bufferOwn (p.[pp, go!"buf"]) bs ∗
    fmtOwn (p.[pp, go!"fmt"]) (p.[pp, go!"buf"]) F wid prec ∗
    intbufOwn (p.[pp, go!"fmt"]) ∗
    p.[pp, go!"arg"] ↦ x ∗
    (∃ v : reflect.Value, p.[pp, go!"value"] ↦ v) ∗
    (∃ b : Bool, p.[pp, go!"reordered"] ↦ b) ∗
    (∃ b : Bool, p.[pp, go!"goodArgNum"] ↦ b) ∗
    p.[pp, go!"panicking"] ↦ false ∗
    p.[pp, go!"erroring"] ↦ false ∗
    p.[pp, go!"wrapErrs"] ↦ false ∗
    (∃ (sl : GoSlice) (ws : List w64), p.[pp, go!"wrappedErrs"] ↦ sl ∗ sl ↦* ws ∗
      ownSliceCap w64 sl (DFrac.own 1)))

/-- `isPrinterA`, whatever the field `arg` holds. -/
def isPrinter (p : Loc) (bs : GoString) (F : fmtFlags) (wid prec : w64) : IProp GF :=
  iprop(∃ x : GoInterface, isPrinterA p x bs F wid prec)

/-- `isPrinter`, whatever the flags, width and precision, of a printer at a non-`nil` address,
whose `fmt` is not at `nil` either (what `pp.free` needs to give the whole struct back to the
pool, `ppFreeElem`: a typed points-to of a struct says its address is not `nil`; the field
points-tos of `isPrinterA` don't). -/
def isPrinterAny (p : Loc) (bs : GoString) : IProp GF :=
  iprop(⌜p ≠ null ∧ p.[pp, go!"fmt"] ≠ null⌝ ∗
    ∃ (F : fmtFlags) (wid prec : w64), isPrinter p bs F wid prec)

end iprops

end fmt

end Perennial
