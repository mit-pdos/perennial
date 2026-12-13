/-
`goose-lean`: Lean goose as a command, the Go translator's drop-in replacement.

    lake exe goose-lean [-out DIR] [-check] MODULE...

For each `MODULE`, an export of a Go package by goose-ast (`Perennial/GoSource/...`, or another
project's), it evaluates the package, translates it (`translateFile`) and writes its generated
file to `DIR/<package path as goose names it>.lean`, and its chunks to the directory of that
name, as goose does (`goose/cmd/goose`). With `-check`, it writes nothing and exits 1 if a file
differs from what is there. A package Lean goose does not translate entirely is reported, its
file not written, and the exit code is 1.
-/
module

public import Perennial.Goose.TranslateFile
public import Perennial.Goose.File
public import Lean

public section

open Lean

namespace Perennial.Goose.CLI

/-- `glang.ImportToLeanPath` without `.lean`: the path of a package's file. -/
def leanPath (pkgPath : String) : String := Naming.goPathToIdentPath pkgPath

/-- The package an export module declares (`<namespace>.pkg`). -/
unsafe def loadPkg (env : Environment) (mod : Name) : IO Go.Package := do
  let some idx := env.header.moduleNames.idxOf? mod | throw (IO.userError s!"{mod}: not imported")
  let some decl := env.header.moduleData[idx]!.constNames.find? fun n =>
      n.getPrefix != .anonymous && n.isStr && n.getString! == "pkg"
    | throw (IO.userError s!"{mod}: no package export")
  IO.ofExcept (env.evalConst Go.Package {} decl)

unsafe def run (args : List String) : IO UInt32 := do
  let rec parse (out : String) (check : Bool) (mods : List String) : List String → String × Bool × List String
    | "-out" :: d :: rest => parse d check mods rest
    | "-check" :: rest => parse out true mods rest
    | m :: rest => parse out check (mods ++ [m]) rest
    | [] => (out, check, mods)
  let (out, check, mods) := parse "." false [] args
  if mods.isEmpty then
    IO.eprintln "usage: goose-lean [-out DIR] [-check] MODULE..."
    return 2
  initSearchPath (← findSysroot)
  let mut status : UInt32 := 0
  for m in mods do
    let mod := m.toName
    let env ← importModules #[{ module := mod }] {} (loadExts := false)
    let src ← loadPkg env mod
    let r := translateFile src
    if !r.failures.isEmpty then
      for (n, e) in r.failures do IO.eprintln s!"{src.path}: {n}: {e}"
      status := 1
      continue
    let base := out ++ "/" ++ leanPath src.path
    for (name, text) in r.pkg.files do
      let file := if name == "" then base ++ ".lean" else base ++ "/" ++ name ++ ".lean"
      let old ← if ← System.FilePath.pathExists file then IO.FS.readFile file else pure ""
      if old == text then continue
      if check then
        IO.eprintln s!"{file}: differs from Lean goose's translation of {src.path}"
        status := 1
      else
        if let some d := (System.FilePath.mk file).parent then IO.FS.createDirAll d
        IO.FS.writeFile file text
  return status

end Perennial.Goose.CLI

@[implemented_by Perennial.Goose.CLI.run]
opaque Perennial.Goose.CLI.runSafe (args : List String) : IO UInt32

def main (args : List String) : IO UInt32 := Perennial.Goose.CLI.runSafe args
