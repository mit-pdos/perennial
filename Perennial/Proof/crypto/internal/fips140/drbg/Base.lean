/-
Shared definitions of the proofs of the Go `crypto/internal/fips140/drbg` package: its
`isPkgInit` (no testing reader).
-/
module

public import Perennial.Proof.ProofPrelude
public import Perennial.Proof.bytes.Base
public import Perennial.Proof.crypto.internal.fips140.Base
public import Perennial.Proof.crypto.internal.sysrand.Base
public import Perennial.Proof.errors.Base
public import Perennial.Proof.io.Base
public import Perennial.Proof.sync.Base
public import Perennial.Proof.sync.atomic.Base
public import Perennial.Code.crypto.internal.fips140.drbg
public import Perennial.GeneratedProof.crypto.internal.fips140.drbg

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

namespace crypto.internal.fips140.drbg

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : crypto.internal.fips140.drbg.Assumptions]

/-- The package-initialized state (persistent: `SetTestingReader`, the one writer of
`testingReader`, is not translated): no testing reader. -/
abbrev isInit : IProp GF :=
  iprop(globalAddr testingReader ↦□ interface.nil)

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.crypto.internal.fips140.drbg :=
  define_is_pkg_init isInit
instance get_isPkgInit_wf_inst : GetIsPkgInitWf (IProp GF) pkg_id.crypto.internal.fips140.drbg :=
  build_get_is_pkg_init_wf

theorem isInit_access :
    isPkgInit (PROP := IProp GF) pkg_id.crypto.internal.fips140.drbg ⊢ isInit (GF := GF) := by
  with_unfolding_all exact isPkgInit_access (PROP := IProp GF) pkg_id.crypto.internal.fips140.drbg

end defs

end crypto.internal.fips140.drbg

end Perennial
