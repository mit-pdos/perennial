/-
Streaming clients call New, Write and Sum. The generic io.Copy
path also requires that the concrete digest lacks ReadFrom and SyscallConn.
All five facts follow from the generated package assumptions.
-/
module

import Perennial.Proof.crypto.sha256.Base
import Perennial.GeneratedProof.crypto.internal.fips140.sha256
import Perennial.Code.io
import Perennial.Code.syscall

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic
open crypto.internal.fips140.sha256

variable [GooseExts] [GoGlobalContext] [GooseSemantics] [GooseInterp]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [go.Semantics]
variable [crypto.sha256.Assumptions]

example : FuncUnfold crypto.sha256.New [] crypto.sha256.New.impl := inferInstance
example : MethodUnfold (go.GoType.PointerType Digest.ty) go!"Write" Digest.Write.impl := inferInstance
example : MethodUnfold (go.GoType.PointerType Digest.ty) go!"Sum" Digest.Sum.impl := inferInstance

variable [io.Assumptions] [syscall.Assumptions]

example : go.typeSetContains (go.GoType.PointerType Digest.ty) io.ReaderFrom.ty = false := by
  rw [go.typeSetContains_underlying, go.typeSetElemsContains_cons,
      go.typeSetElemContains_method_none _ (by
        simp [go.methodSetLookup_cons, go.methodSetLookup_nil])]

example : go.typeSetContains (go.GoType.PointerType Digest.ty) syscall.Conn.ty = false := by
  rw [go.typeSetContains_underlying, go.typeSetElemsContains_cons,
      go.typeSetElemContains_method_none _ (by
        simp [go.methodSetLookup_cons, go.methodSetLookup_nil])]

end Perennial
