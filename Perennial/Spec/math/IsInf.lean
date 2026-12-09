/-
`math.IsInf`'s spec.
-/
module

public import Perennial.Proof.math.Base

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std ieee754

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : math.Assumptions]

/-- `math.IsInf(f, sign)`: whether `f` is an infinity of the sign `sign` asks for: `+∞` if
`sign ≥ 0`, `-∞` if `sign ≤ 0` (either if `sign = 0`). (It compares `f`, `|f|` if `sign = 0` and `-f`
if `sign < 0`, with `MaxFloat64`.) -/
abbrev math.IsInf.spec : Prop :=
  ∀ (f sign : w64),
    {{ isPkgInit (PROP := IProp GF) pkg_id.math }}
      (App (App (Val (@! IsInf)) (Val #f)) (Val #sign))
    {{ (b : Bool), RET #b;
      ⌜b = true ↔ (0 ≤ sint.Z sign ∧ binary64.decode f = .inf false) ∨
        (sint.Z sign ≤ 0 ∧ binary64.decode f = .inf true)⌝ }}

end spec

end Perennial
