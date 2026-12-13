/-
`crypto.internal.fips140.drbg.initialize'`'s spec.
-/
module

public import Perennial.Proof.crypto.internal.fips140.drbg.Base

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : crypto.internal.fips140.drbg.Assumptions]

/-- The package's `initialize'`, for a run whose `fips140` GODEBUG setting is unset or `off`
(`crypto/internal/fips140`'s initialization needs it, and `init`'s self-test returns at once
only with FIPS 140-3 mode off). -/
abbrev crypto.internal.fips140.drbg.initialize'.spec : Prop :=
  crypto.fips140.godebugFips140 = go!"" ∨ crypto.fips140.godebugFips140 = go!"off" →
  ∀ (get_is_pkg_init : GoString → IProp GF),
  GetIsPkgInitProp pkg_id.crypto.internal.fips140.drbg get_is_pkg_init →
    {{ ownInitializing get_is_pkg_init }}
      (App (Val initialize') (Val #()))
    {{ RET #(); ownInitializing get_is_pkg_init ∗
        isPkgInit (PROP := IProp GF) pkg_id.crypto.internal.fips140.drbg }}

end spec

end Perennial
