/-
`crypto.internal.fips140.CAST`'s spec.
-/
module

public import Perennial.Proof.crypto.internal.fips140.Base

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : crypto.internal.fips140.Assumptions]

/-- `CAST(name, f)` (the Go model, `goose/model/overlay/crypto/internal/fips140`), FIPS 140-3 mode being off
(`isPkgInit`): for a `name` with none of `,#=:`, it returns without calling `f`. -/
abbrev crypto.internal.fips140.CAST.spec : Prop :=
  ∀ (name : GoString) (f : GoFunc), (∀ c ∈ name, c ∉ go!",#=:") →
    {{ isPkgInit (PROP := IProp GF) pkg_id.crypto.internal.fips140 }}
      (App (App (Val (@! CAST)) (Val #name)) (Val #f))
    {{ RET #(); True }}

end spec

end Perennial
