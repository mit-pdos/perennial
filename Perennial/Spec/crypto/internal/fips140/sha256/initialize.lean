/-
`crypto.internal.fips140.sha256.initialize'`'s spec.
-/
module

public import Perennial.Proof.crypto.internal.fips140.sha256.Base

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : crypto.internal.fips140.sha256.Assumptions]

/-- Initialize the SHA-256 package when GODEBUG leaves FIPS mode unset or off. -/
abbrev crypto.internal.fips140.sha256.initialize'.spec : Prop :=
  crypto.fips140.godebugFips140 = go!"" ∨ crypto.fips140.godebugFips140 = go!"off" →
  ∀ (get_is_pkg_init : GoString → IProp GF),
  GetIsPkgInitProp pkg_id.crypto.internal.fips140.sha256 get_is_pkg_init →
    {{ ownInitializing get_is_pkg_init }}
      (App (Val initialize') (Val #()))
    {{ RET #(); ownInitializing get_is_pkg_init ∗
        isPkgInit (PROP := IProp GF) pkg_id.crypto.internal.fips140.sha256 }}

end spec

end Perennial
