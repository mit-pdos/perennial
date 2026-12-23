/-
`strings.TrimSpace`'s spec.
-/
module

public import Perennial.Proof.strings.TrimDefs

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : strings.Assumptions]

/-- `strings.TrimSpace(s)`: `s` without its leading and trailing white space (the runes a range loop
decodes on which `unicode.IsSpace` holds), `trimSpace s`; `s` itself if its first and last bytes are
ASCII and not white space (`trimSpace_eq_self`). -/
abbrev strings.TrimSpace.spec : Prop :=
  ∀ (s : GoString),
    {{ isPkgInit (PROP := IProp GF) pkg_id.strings }}
      (App (Val (@! TrimSpace)) (Val #s))
    {{ RET #(strings.trimSpace s); True }}

end spec

end Perennial
