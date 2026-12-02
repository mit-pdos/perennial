/-
`crypto.internal.fips140deps.godebug.Value`'s spec.
-/
module

public import Perennial.Proof.crypto.internal.fips140deps.godebug.Base

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : crypto.internal.fips140deps.godebug.Assumptions]

/-- `Value("#fips140")`: the text of the run's `fips140` GODEBUG setting
(`crypto.fips140.godebugFips140`), or `""` (`TrustedCode/crypto/internal/fips140deps/godebug.lean`). -/
abbrev crypto.internal.fips140deps.godebug.Value.spec : Prop :=
  {{ (True : IProp GF) }}
    (App (Val (@! Value)) (Val #(go!"#fips140")))
  {{ (v : GoString), RET #v; ⌜v = crypto.fips140.godebugFips140 ∨ v = go!""⌝ }}

end spec

end Perennial
