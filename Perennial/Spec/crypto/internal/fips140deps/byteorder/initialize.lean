/-
`crypto/internal/fips140deps/byteorder.initialize'`'s spec.
-/
module

public import Perennial.Proof.crypto.internal.fips140deps.byteorder.Base

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : crypto.internal.fips140deps.byteorder.Assumptions]

/-- The package's `initialize'`. -/
abbrev crypto.internal.fips140deps.byteorder.initialize'.spec : Prop :=
  ∀ (get_is_pkg_init : GoString → IProp GF),
  GetIsPkgInitProp pkg_id.crypto.internal.fips140deps.byteorder get_is_pkg_init →
    {{ ownInitializing get_is_pkg_init }}
      (App (Val initialize') (Val #()))
    {{ RET #(); ownInitializing get_is_pkg_init ∗
        isPkgInit (PROP := IProp GF) pkg_id.crypto.internal.fips140deps.byteorder }}

end spec

end Perennial
