/-
`crypto/rand.initialize'`'s spec.
-/
module

public import Perennial.Proof.crypto.rand.Base

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : crypto.rand.Assumptions]

/-- The package's `initialize'`, for a run whose `fips140` GODEBUG setting is unset or `off`
(`crypto/internal/fips140`'s and `drbg`'s initialization need it): it establishes
`crypto/rand`'s `isPkgInit`, `Reader` holding the default reader (`isInitialized`). -/
abbrev crypto.rand.initialize'.spec : Prop :=
  crypto.fips140.godebugFips140 = go!"" ∨ crypto.fips140.godebugFips140 = go!"off" →
  ∀ (get_is_pkg_init : GoString → IProp GF),
  GetIsPkgInitProp pkg_id.crypto.rand get_is_pkg_init →
    {{ ownInitializing get_is_pkg_init }}
      (App (Val initialize') (Val #()))
    {{ RET #(); ownInitializing get_is_pkg_init ∗
        isPkgInit (PROP := IProp GF) pkg_id.crypto.rand }}

end spec

end Perennial
