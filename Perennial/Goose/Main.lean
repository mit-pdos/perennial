/-
`goose-lean`: Lean goose as a command, the Go translator's drop-in replacement.

    goose-lean [-out DIR] [-check] [-j N] EXPORT.lean...

For each export of a Go package by goose-ast (`goose-ast -out`), it reads the package
(`ReadSource.readPackage`: the export's text parsed as data, not elaborated), translates it
(`translateFile`) and writes its generated file to `DIR/<package path as goose names it>.lean`,
and its chunks to the directory of that name, as goose does (`goose/cmd/goose`). Packages are
translated in parallel (`-j`, default: every core). With `-check`, it writes nothing and exits 1
if a file differs from what is there. A package Lean goose does not translate entirely is
reported, its file not written, and the exit code is 1.
-/
module

public import Perennial.Goose.TranslateFile
public import Perennial.Goose.File
public import Perennial.Goose.ReadSource

public section

namespace Perennial.Goose.CLI

/-- What happened to one package: its messages, and whether it failed. -/
structure Outcome where
  msgs : List String := []
  failed : Bool := false

/-- Translate the export `file` and write (or, with `check`, compare) its files under `out`. -/
def runFile (out : String) (check : Bool) (file : String) : IO Outcome := do
  let text ← IO.FS.readFile file
  let src ← match ReadSource.readPackage text with
    | .ok p => pure p
    | .error e => return { msgs := [s!"{file}: cannot read the export: {e}"], failed := true }
  let r := translateFile src
  if !r.failures.isEmpty then
    return { msgs := r.failures.map fun (n, e) => s!"{src.path}: {n}: {e}", failed := true }
  let base := out ++ "/" ++ Naming.goPathToIdentPath src.path
  let mut o : Outcome := {}
  for (name, t) in r.pkg.files do
    let f := if name == "" then base ++ ".lean" else base ++ "/" ++ name ++ ".lean"
    let old ← if ← System.FilePath.pathExists f then IO.FS.readFile f else pure ""
    if old == t then continue
    if check then
      o := { o with msgs := o.msgs ++ [s!"{f}: differs from Lean goose's translation of {src.path}"], failed := true }
    else
      if let some d := (System.FilePath.mk f).parent then IO.FS.createDirAll d
      IO.FS.writeFile f t
  -- `util.WriteChunks`: the chunks the package no longer has are removed
  let names := r.pkg.files.map (·.1)
  if ← System.FilePath.isDir base then
    for e in ← System.FilePath.readDir base do
      let n := e.fileName
      if n.startsWith "chunk" && n.endsWith ".lean" && !names.contains (n.dropEnd 5).toString then
        if check then
          o := { o with msgs := o.msgs ++ [s!"{e.path}: a chunk Lean goose's translation of {src.path} does not have"], failed := true }
        else
          IO.FS.removeFile e.path
  return o

def run (args : List String) : IO UInt32 := do
  let rec parse (out : String) (check : Bool) (j : Nat) (files : List String) :
      List String → String × Bool × Nat × List String
    | "-out" :: d :: rest => parse d check j files rest
    | "-check" :: rest => parse out true j files rest
    | "-j" :: n :: rest => parse out check n.toNat! files rest
    | f :: rest => parse out check j (files ++ [f]) rest
    | [] => (out, check, j, files)
  let (out, check, j, files) := parse "." false 0 [] args
  if files.isEmpty then
    IO.eprintln "usage: goose-lean [-out DIR] [-check] [-j N] EXPORT.lean..."
    return 2
  let j := if j == 0 then 64 else j
  let mut status : UInt32 := 0
  -- `j` packages at a time, each on a thread of its own
  let mut rest := files
  while !rest.isEmpty do
    let batch := rest.take j
    rest := rest.drop j
    let tasks ← batch.mapM fun f => IO.asTask (runFile out check f) (prio := .dedicated)
    for (f, t) in batch.zip tasks do
      match t.get with
      | .ok o =>
        for m in o.msgs do IO.eprintln m
        if o.failed then status := 1
      | .error e =>
        IO.eprintln s!"{f}: {e}"
        status := 1
  return status

end Perennial.Goose.CLI

def main (args : List String) : IO UInt32 := Perennial.Goose.CLI.run args
