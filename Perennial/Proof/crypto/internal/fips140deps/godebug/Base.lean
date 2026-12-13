/-
Shared definitions of the proofs of the Go `crypto/internal/fips140deps/godebug` package: its
`isPkgInit` (no facts).
-/
module

public import Perennial.Proof.ProofPrelude
public import Perennial.Code.crypto.internal.fips140deps.godebug
public import Perennial.GeneratedProof.crypto.internal.fips140deps.godebug

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

namespace crypto.internal.fips140deps.godebug

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : crypto.internal.fips140deps.godebug.Assumptions]

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.crypto.internal.fips140deps.godebug :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst : GetIsPkgInitWf (IProp GF) pkg_id.crypto.internal.fips140deps.godebug :=
  build_get_is_pkg_init_wf

end defs

end crypto.internal.fips140deps.godebug

end Perennial
