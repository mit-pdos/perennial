import MiniGo.Compiler

namespace MiniGo

/-- Compile `p` to the file `path`. -/
def writeExecutable (p : Program) (path : System.FilePath) : IO Unit := do
  let some bytes := compile p | throw (IO.userError "minigo: cannot compile the program")
  IO.FS.writeBinFile path ⟨(bytes.map (UInt8.ofBitVec ·)).toArray⟩
  let rx : IO.AccessRight := { read := true, execution := true }
  IO.setAccessRights path { user := { rx with write := true }, group := rx, other := rx }

/-- What the files that `cmd/minigo-ast` generates run: the argument is the file
to write. -/
def main (p : Program) : List String → IO UInt32
  | [path] => do writeExecutable p path; return 0
  | _ => do IO.eprintln "expected the output file as the only argument"; return 1

end MiniGo
