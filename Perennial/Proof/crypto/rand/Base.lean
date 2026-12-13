/-
Shared definitions of the proofs of the Go `crypto/rand` package: its `isPkgInit`
(`isInitialized`: `Reader` holds the default reader, `crypto/internal/rand`'s).
-/
module

public import Perennial.Proof.math.big.Base
public import Perennial.Proof.io.Base
public import Perennial.Proof.crypto.internal.boring.Base
public import Perennial.Proof.crypto.internal.fips140.drbg.Base
public import Perennial.Proof.crypto.internal.rand.Base
public import Perennial.Code.crypto.rand
public import Perennial.GeneratedProof.crypto.rand

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

namespace crypto.rand

section wps
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- What `crypto/rand`'s initialization gives: its package-level `Reader` (an `io.Reader`)
holds the default reader, `crypto/internal/rand`'s `reader{}` (persistent: no translated code
assigns `Reader`; a program that does is outside the specs). -/
def isInitialized : IProp GF :=
  iprop("#Reader" ∷ (globalAddr Reader ↦□ crypto.internal.rand.defaultReader : IProp GF))

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.crypto.rand :=
  define_is_pkg_init isInitialized
instance get_isPkgInit_wf_inst : GetIsPkgInitWf (IProp GF) pkg_id.crypto.rand :=
  build_get_is_pkg_init_wf

theorem isInitialized_access :
    isPkgInit (PROP := IProp GF) pkg_id.crypto.rand ⊢ isInitialized :=
  isPkgInit_access (PROP := IProp GF) pkg_id.crypto.rand

end wps

end crypto.rand

end Perennial
