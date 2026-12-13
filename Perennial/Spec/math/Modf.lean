/-
`math.Modf`'s spec.
-/
module

public import Perennial.Proof.math.Base
public import Perennial.Golang.Theory.FloatInt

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

/-- `math.Modf(f)`: `f`'s integer part, rounded toward zero (`FloatValue.trunc`), and its fractional
part with `f`'s sign (`FloatValue.fract`: `f - Trunc(f)`, exact; NaN for `±∞` and NaN). -/
abbrev math.Modf.spec : Prop :=
  ∀ (f : w64),
    {{ isPkgInit (PROP := IProp GF) pkg_id.math }}
      (App (Val (@! Modf)) (Val #f))
    {{ (i fr : w64), RET (PairV #i #fr);
      ⌜binary64.decode i = (binary64.decode f).trunc ∧ binary64.decode fr = (binary64.decode f).fract⌝ }}

end spec

end Perennial
