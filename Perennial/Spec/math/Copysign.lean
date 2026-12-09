/-
`math.Copysign`'s spec.
-/
module

public import Perennial.Proof.math.Base

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : math.Assumptions]

/-- `math.Copysign(f, sign)`: `f`'s bits with `sign`'s sign bit (its value
`(binary64.decode f).withSign sign.msb`, `binary64.decode_copysign`). -/
abbrev math.Copysign.spec : Prop :=
  ∀ (f sign : w64),
    {{ isPkgInit (PROP := IProp GF) pkg_id.math }}
      (App (App (Val (@! Copysign)) (Val #f)) (Val #sign))
    {{ RET #((f &&& ~~~(W64 9223372036854775808)) ||| (sign &&& W64 9223372036854775808)); True }}

end spec

end Perennial
