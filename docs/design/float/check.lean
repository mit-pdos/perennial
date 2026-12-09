/-
The differential test of the IEEE 754 definitions (`Perennial/Golang/Defn/Float.lean`) against
Go: reads the vectors printed by `gen/main.go` and checks that Go's result bits encode the value
that the Lean definitions compute (`Format.encodes`: its unique bit pattern, or any NaN if the
value is NaN), so Lean predicts a NaN exactly when Go produces one. See README.md.

The float-to-integer lines (`f64toT`/`f32toT a r`, `r` the bits of `T(x)` at `T`'s width) check
`convert_float64_to_integer` and `convert_float32_to_integer`: when `x` has a truncation
(`float64Trunc`, `float32Trunc`) within `T`'s bounds (`intBounds` below, the values of
`go.integerBounds`, proved in `Perennial/Golang/Theory/FloatRound.lean`'s `integerBounds_*`), Go's
result is that integer at `T`'s width (`T(n)` of the untyped integer `n`); otherwise (NaN, `±∞`,
out of range) the model allows any value, and the line is counted as arbitrary, not compared.

Usage: lake env lean --run docs/design/float/check.lean vectors.txt
-/
import Perennial.Golang.Defn.Float

open Perennial ieee754

def parseHex (s : String) : Option Nat :=
  s.foldl (fun acc c => acc.bind fun n =>
    if '0' ≤ c ∧ c ≤ '9' then some (16 * n + (c.toNat - '0'.toNat))
    else if 'a' ≤ c ∧ c ≤ 'f' then some (16 * n + (c.toNat - 'a'.toNat + 10))
    else none) (some 0)

/-- The width, and the least and greatest values, of the integer type named `T` in `f64toT`. -/
def intBounds : String → Option (Nat × Int × Int)
  | "int" | "int64" => some (64, -2 ^ 63, 2 ^ 63 - 1)
  | "int8" => some (8, -2 ^ 7, 2 ^ 7 - 1)
  | "int16" => some (16, -2 ^ 15, 2 ^ 15 - 1)
  | "int32" => some (32, -2 ^ 31, 2 ^ 31 - 1)
  | "uint" | "uint64" | "uintptr" => some (64, 0, 2 ^ 64 - 1)
  | "uint8" => some (8, 0, 2 ^ 8 - 1)
  | "uint16" => some (16, 0, 2 ^ 16 - 1)
  | "uint32" => some (32, 0, 2 ^ 32 - 1)
  | _ => none

/-- A float-to-integer line `f64toT a want`: `some (some ok)` if the truncation of `a` fits `T`
(`ok`: Go's bits are that integer's), `some none` if the result is arbitrary, `none` if `op` is
not such a line. -/
def checkF2i (op : String) (args : List Nat) (want : String) : Option (Option Bool) := do
  let (trunc, ty) ← match op.take 5 |>.toString, args with
    | "f64to", [a] => some (float64Trunc (.ofNat 64 a), (op.drop 5).toString)
    | "f32to", [a] => some (float32Trunc (.ofNat 32 a), (op.drop 5).toString)
    | _, _ => none
  let (w, lo, hi) ← intBounds ty
  let g ← parseHex want
  return match trunc with
    | some n => if lo ≤ n ∧ n ≤ hi then some (BitVec.ofInt w n == BitVec.ofNat w g) else none
    | none => none

/-- Whether Lean agrees with Go's `want` on `op args`: `none` for an unknown line. -/
def check (op : String) (args : List Nat) (want : String) : Option Bool := do
  -- `float64Encodes d g`, decided
  let h64 (d : FloatValue) : Option Bool := do
    let g : w64 := BitVec.ofNat 64 (← parseHex want)
    return match binary64.encode d with | some b => b == g | none => float64IsNaN g
  let h32 (d : FloatValue) : Option Bool := do
    let g : w32 := BitVec.ofNat 32 (← parseHex want)
    return match binary32.encode d with | some b => b == g | none => float32IsNaN g
  -- the bits of a conversion that never yields NaN
  let b64 (r : w64) : Option Bool := do return r == BitVec.ofNat 64 (← parseHex want)
  let hb (r : Bool) : Option Bool := return toString r == want
  match op, args with
  | "add64", [a, b] => h64 (float64Add (.ofNat 64 a) (.ofNat 64 b))
  | "sub64", [a, b] => h64 (float64Sub (.ofNat 64 a) (.ofNat 64 b))
  | "mul64", [a, b] => h64 (float64Mul (.ofNat 64 a) (.ofNat 64 b))
  | "div64", [a, b] => h64 (float64Div (.ofNat 64 a) (.ofNat 64 b))
  | "leb64", [a, b] => hb (float64Leb (.ofNat 64 a) (.ofNat 64 b))
  | "eq64", [a, b] => hb (float64Eq (.ofNat 64 a) (.ofNat 64 b))
  | "lt64", [a, b] =>
    hb (float64Leb (.ofNat 64 a) (.ofNat 64 b) && !float64Eq (.ofNat 64 a) (.ofNat 64 b))
  | "neg64", [a] => h64 (float64Neg (.ofNat 64 a))
  | "f64to32", [a] => h32 (binary64.convert binary32 (.ofNat 64 a))
  | "add32", [a, b] => h32 (float32Add (.ofNat 32 a) (.ofNat 32 b))
  | "sub32", [a, b] => h32 (float32Sub (.ofNat 32 a) (.ofNat 32 b))
  | "mul32", [a, b] => h32 (float32Mul (.ofNat 32 a) (.ofNat 32 b))
  | "div32", [a, b] => h32 (float32Div (.ofNat 32 a) (.ofNat 32 b))
  | "leb32", [a, b] => hb (float32Leb (.ofNat 32 a) (.ofNat 32 b))
  | "eq32", [a, b] => hb (float32Eq (.ofNat 32 a) (.ofNat 32 b))
  | "neg32", [a] => h32 (float32Neg (.ofNat 32 a))
  | "i64to64", [a] => b64 (int64ToFloat64 (.ofNat 64 a))
  | "u64to64", [a] => b64 (uint64ToFloat64 (.ofNat 64 a))
  | "i32to64", [a] => b64 (int32ToFloat64 (.ofNat 32 a))
  | "u32to64", [a] => b64 (uint32ToFloat64 (.ofNat 32 a))
  | _, _ => none

def main (argv : List String) : IO UInt32 := do
  let [path] := argv | IO.eprintln "usage: check.lean vectors.txt"; return 2
  let mut total := 0
  let mut bad := 0
  let mut arbitrary := 0
  let mut perOp : Std.HashMap String Nat := {}
  for line in (← IO.FS.lines path) do
    let ws := (line.splitOn " ").filter (· ≠ "")
    let some (op, rest) := (ws.head?.map (fun op => (op, ws.tail))) | continue
    let some want := rest.getLast? | continue
    let some args := (rest.dropLast.mapM parseHex) | IO.eprintln s!"bad line: {line}"; return 2
    let res := match checkF2i op args want with
      | some (some ok) => some ok
      | some none => some true
      | none => check op args want
    if let some none := checkF2i op args want then
      arbitrary := arbitrary + 1
    match res with
    | none => IO.eprintln s!"bad line: {line}"; return 2
    | some ok =>
      total := total + 1
      perOp := perOp.insert op (perOp.getD op 0 + 1)
      unless ok do
        bad := bad + 1
        if bad ≤ 20 then IO.println s!"MISMATCH: {line}"
  for (op, k) in perOp.toList.mergeSort (fun a b => a.1 ≤ b.1) do
    IO.println s!"  {op}: {k}"
  IO.println s!"{total} vectors ({arbitrary} of them arbitrary, not compared), {bad} mismatches"
  return if bad = 0 then 0 else 1
