/-
`crypto.internal.fips140.drbg.Read`'s spec.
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

/-- `Read(b)`, with no testing reader and FIPS 140-3 mode off (`isPkgInit`): `sysrand.Read(b)`,
which fills `b` or ends the process. -/
abbrev crypto.internal.fips140.drbg.Read.spec : Prop :=
  ∀ (b : GoSlice) (xs : List w8),
    {{ isPkgInit (PROP := IProp GF) pkg_id.crypto.internal.fips140.drbg ∗ b ↦* xs }}
      (App (Val (@! Read)) (Val #b))
    {{ RET #(); ∃ ys : List w8, ⌜ys.length = xs.length⌝ ∗ b ↦* ys }}

end spec

end Perennial
