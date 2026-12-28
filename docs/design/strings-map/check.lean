/-
The differential test of the pure functions in the specs of `strings.Map` and `strings.ToLower` (`strings.mapRunes`),
`unicode.ToLower` (`unicode.toLower`), and `utf8.AppendRune` and `utf8.RuneLen` (`go.runeString`) against Go: reads the
vectors printed by `gen/main.go` and compares each result with what the Lean definition computes. See README.md.

Usage: lake env lean --run docs/design/strings-map/check.lean vectors.txt
-/
import Perennial.Spec.strings.Map
import Perennial.Spec.strings.ToLower
import Perennial.Spec.unicode.ToLower
import Perennial.Spec.unicode.utf8.RuneLen

open Perennial

def hexDigit (c : Char) : Nat :=
  if '0' ≤ c ∧ c ≤ '9' then c.toNat - '0'.toNat else c.toNat - 'a'.toNat + 10

def parseBytes : List Char → GoString
  | a :: b :: cs => BitVec.ofNat 8 (16 * hexDigit a + hexDigit b) :: parseBytes cs
  | _ => []

def parseStr (s : String) : GoString := if s == "-" then [] else parseBytes s.toList

/-- The mappings of `gen/main.go`, by name. -/
def mapping : String → Option (w32 → w32)
  | "lower" => some unicode.toLower
  | "id" => some id
  | "succ" => some (· + W32 1)
  | "x" => some fun _ => W32 120
  | "err" => some fun _ => W32 0xFFFD
  | "fixerr" => some fun r => if r = W32 0xFFFD then W32 63 else r
  | "four" => some fun _ => W32 0x10348
  | "asciierr" => some fun r => if sint.Z r < 128 then W32 0x2C65 else r
  | _ => none

/-- `RuneLen`'s result as its spec states it. -/
def runeLen (r : w32) : Int :=
  if 0 ≤ sint.Z r ∧ sint.Z r < 0xD800 ∨ 0xDFFF < sint.Z r ∧ sint.Z r ≤ 0x10FFFF then
    (go.runeString (sint.Z r)).length else -1

/-- Whether a line agrees; `none` if it is not a vector. -/
def check (op a want : String) : Option Bool :=
  if op == "ToLower" then some (strings.mapRunes unicode.toLower (parseStr a) == parseStr want)
  else if op.startsWith "Map." then
    (mapping (op.drop 4).toString).map fun f => strings.mapRunes f (parseStr a) == parseStr want
  else do
    let r ← a.toInt?
    if op == "unicode.ToLower" then return sint.Z (unicode.toLower (W32 r)) == (← want.toInt?)
    else if op == "AppendRune" then return go.runeString (sint.Z (W32 r)) == parseStr want
    else if op == "RuneLen" then return runeLen (W32 r) == (← want.toInt?)
    else none

def main (args : List String) : IO UInt32 := do
  let [file] := args | IO.eprintln "usage: check.lean vectors.txt"; return 2
  let h ← IO.FS.Handle.mk file .read
  let mut n := 0
  let mut bad := 0
  let mut counts : List (String × Nat) := []
  repeat
    let line ← h.getLine
    if line.isEmpty then break
    match line.trimAscii.toString.splitOn " " with
    | [op, a, want] =>
      n := n + 1
      counts := if counts.any (·.1 == op) then counts.map fun e => if e.1 == op then (op, e.2 + 1) else e
        else counts ++ [(op, 1)]
      if check op a want != some true then
        bad := bad + 1
        if bad ≤ 20 then IO.println s!"MISMATCH {line.trimAscii}"
    | _ => IO.println s!"not a vector: {line}"; return 2
  for (op, k) in counts do IO.println s!"{op}: {k}"
  IO.println s!"{n} vectors, {bad} mismatches"
  return if bad == 0 && n != 0 then 0 else 1
