/-
Shared definitions of the proofs of the Go `crypto/internal/rand` package: the default reader
(`reader{}` as an `io.Reader`) and the package's `isPkgInit` (`Reader` holds it).
-/
module

public import Perennial.Proof.ProofPrelude
public import Perennial.Proof.crypto.internal.boring.Base
public import Perennial.Proof.crypto.internal.fips140.drbg.Base
public import Perennial.Proof.io.Base
public import Perennial.Code.crypto.internal.rand
public import Perennial.GeneratedProof.crypto.internal.rand

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

namespace crypto.internal.rand

section defs
variable [GooseExts] [go_gctx : GoGlobalContext]

/-- The default reader, `reader{}` (`var Reader io.Reader = reader{}`), as an interface value. -/
def defaultReaderOk : GoInterfaceOk :=
  interface.mk reader.ty #(zero_val reader)

/-- `defaultReaderOk` as an `io.Reader` value. -/
def defaultReader : GoInterface :=
  interface.ok defaultReaderOk

end defs

section init
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : crypto.internal.rand.Assumptions]

/-- The package-initialized state (persistent: the one writer of `Reader` is its initializer):
`Reader` holds the default reader. -/
abbrev isInit : IProp GF :=
  iprop(globalAddr Reader ↦□ defaultReader)

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.crypto.internal.rand :=
  define_is_pkg_init isInit
instance get_isPkgInit_wf_inst : GetIsPkgInitWf (IProp GF) pkg_id.crypto.internal.rand :=
  build_get_is_pkg_init_wf

theorem isInit_access :
    isPkgInit (PROP := IProp GF) pkg_id.crypto.internal.rand ⊢ isInit (GF := GF) := by
  with_unfolding_all exact isPkgInit_access (PROP := IProp GF) pkg_id.crypto.internal.rand

end init

end crypto.internal.rand

end Perennial
