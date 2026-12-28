/-
Shared definitions of the proofs of the Go `crypto/internal/fips140deps/byteorder` package: its `isPkgInit` (the package has no variables).
-/
module

public import Perennial.Proof.ProofPrelude
public import Perennial.Code.crypto.internal.fips140deps.byteorder
public import Perennial.GeneratedProof.crypto.internal.fips140deps.byteorder
public import Perennial.Proof.internal.byteorder.Base

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

namespace crypto.internal.fips140deps.byteorder

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : crypto.internal.fips140deps.byteorder.Assumptions]

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.crypto.internal.fips140deps.byteorder :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst : GetIsPkgInitWf (IProp GF) pkg_id.crypto.internal.fips140deps.byteorder :=
  build_get_is_pkg_init_wf

end defs

end crypto.internal.fips140deps.byteorder

end Perennial
