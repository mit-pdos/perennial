/-
The differential test of the pure functions in the specs of `strings.Split` (`strings.split`) and `strings.SplitN`
(`strings.splitN`) against Go: reads the vectors printed by `gen/main.go` and compares each result with what the Lean
definition computes. See README.md.

Usage: lake env lean --run docs/design/strings-split/check.lean vectors.txt
-/
import Perennial.Spec.strings.Split
import Perennial.Spec.strings.SplitN

open Perennial

def hexDigit (c : Char) : Nat :=
  if '0' ≤ c ∧ c ≤ '9' then c.toNat - '0'.toNat else c.toNat - 'a'.toNat + 10

def parseBytes : List Char → GoString
  | a :: b :: cs => BitVec.ofNat 8 (16 * hexDigit a + hexDigit b) :: parseBytes cs
  | _ => []

def parseStr (s : String) : GoString := if s == "-" then [] else parseBytes s.toList

def parseAll (s : String) : List GoString :=
  if ["nil", "none"].contains s then [] else (s.splitOn ",").map parseStr

/-- Whether a line agrees; `none` if it is not a vector. `Split`'s spec is for a non-empty separator; for an empty one
the vector is compared with `splitN` at `-1`, which the code calls the same function with. The nil slice is `SplitN`'s
result exactly at `n = 0` (its spec says so in that direction). -/
def check (op s sep n want : String) : Option Bool := do
  let n ← n.toInt?
  let s := parseStr s
  let sep := parseStr sep
  if op == "Split" then
    return and (or sep.isEmpty (strings.split s sep == parseAll want)) (strings.splitN s sep n == parseAll want)
  else if op == "SplitN" then
    return and (strings.splitN s sep n == parseAll want) ((n == 0) == (want == "nil"))
  else none

def main (args : List String) : IO UInt32 := do
  let [file] := args | IO.eprintln "usage: check.lean vectors.txt"; return 2
  let h ← IO.FS.Handle.mk file .read
  let mut n := 0
  let mut bad := 0
  let mut empty := 0
  let mut counts : List (String × Nat) := []
  repeat
    let line ← h.getLine
    if line.isEmpty then break
    match line.trimAscii.toString.splitOn " " with
    | [op, s, sep, k, want] =>
      n := n + 1
      if sep == "-" then empty := empty + 1
      counts := if counts.any (·.1 == op) then counts.map fun e => if e.1 == op then (op, e.2 + 1) else e
        else counts ++ [(op, 1)]
      if check op s sep k want != some true then
        bad := bad + 1
        if bad ≤ 20 then IO.println s!"MISMATCH {line.trimAscii}"
    | _ => IO.println s!"not a vector: {line}"; return 2
  for (op, k) in counts do IO.println s!"{op}: {k}"
  IO.println s!"with an empty separator: {empty}"
  IO.println s!"{n} vectors, {bad} mismatches"
  return if and (bad == 0) (n != 0) then 0 else 1
