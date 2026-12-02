/-
Shared definitions of the proofs of the Go `crypto/internal/sysrand` package: its `isPkgInit`
(no facts).
-/
module

public import Perennial.Proof.ProofPrelude
public import Perennial.Proof.internal.gomodel.Base
public import Perennial.Proof.syscall.Base
public import Perennial.Code.crypto.internal.sysrand
public import Perennial.GeneratedProof.crypto.internal.sysrand

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

namespace crypto.internal.sysrand

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : crypto.internal.sysrand.Assumptions]

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.crypto.internal.sysrand :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst : GetIsPkgInitWf (IProp GF) pkg_id.crypto.internal.sysrand :=
  build_get_is_pkg_init_wf

end defs

end crypto.internal.sysrand

end Perennial
