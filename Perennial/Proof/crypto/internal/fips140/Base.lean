/-
Shared definitions of the proofs of the Go `crypto/internal/fips140` package: its `isPkgInit`
(`Enabled` is `false`: FIPS 140-3 mode is off).
-/
module

public import Perennial.Proof.ProofPrelude
public import Perennial.Proof.strings.Base
public import Perennial.Proof.crypto.internal.fips140deps.godebug.Base
public import Perennial.Code.crypto.internal.fips140
public import Perennial.GeneratedProof.crypto.internal.fips140

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

namespace crypto.internal.fips140

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : crypto.internal.fips140.Assumptions]

/-- The package-initialized state (persistent: nothing translated writes `Enabled` after
`init`): FIPS 140-3 mode is off. `init` establishes it when the run's `fips140` GODEBUG
setting is unset or `off` (`crypto.internal.fips140.initialize'.spec`). -/
abbrev isInit : IProp GF :=
  iprop(globalAddr Enabled ↦□ false)

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.crypto.internal.fips140 :=
  define_is_pkg_init isInit
instance get_isPkgInit_wf_inst : GetIsPkgInitWf (IProp GF) pkg_id.crypto.internal.fips140 :=
  build_get_is_pkg_init_wf

theorem isInit_access :
    isPkgInit (PROP := IProp GF) pkg_id.crypto.internal.fips140 ⊢ isInit (GF := GF) := by
  with_unfolding_all exact isPkgInit_access (PROP := IProp GF) pkg_id.crypto.internal.fips140

end defs

end crypto.internal.fips140

end Perennial
