/-
`crypto/sha256.initialize'`'s spec.
-/
module

public import Perennial.Proof.crypto.sha256.Base

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] {ok : Sha256Filter} [HasSha256 ok]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : crypto.sha256.Assumptions]

/-- The internal SHA-256 package runs its conditional self-test at initialization.
The linked proof uses the existing disabled-FIPS case of `fips140.CAST`. -/
abbrev crypto.sha256.initialize'.spec : Prop :=
  crypto.fips140.godebugFips140 = go!"" ∨ crypto.fips140.godebugFips140 = go!"off" →
  ∀ (get_is_pkg_init : GoString → IProp GF),
  GetIsPkgInitProp pkg_id.crypto.sha256 get_is_pkg_init →
    {{ ownInitializing get_is_pkg_init }}
      (App (Val initialize') (Val #()))
    {{ RET #(); ownInitializing get_is_pkg_init ∗
        isPkgInit (PROP := IProp GF) pkg_id.crypto.sha256 }}

end spec

end Perennial
