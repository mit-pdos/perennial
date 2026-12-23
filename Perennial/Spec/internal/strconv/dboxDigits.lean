/-
`internal.strconv.dboxDigits`'s spec.
-/
module

public import Perennial.Proof.internal.strconv.FtoaBasics

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : internal.strconv.Assumptions]

/-- `dboxDigits(d, mant, exp)`: `d`, whose slice has room for the 20 digits of a `uint64`, then
holds some digits (which are not stated). -/
abbrev internal.strconv.dboxDigits.spec : Prop :=
  ∀ (d : Loc) (dv : decimalSlice) (xs : List w8) (mant exp : w64), 20 ≤ xs.length →
    {{ (d ↦ dv ∗ dv.d' ↦* xs : IProp GF) }}
      (App (App (App (Val (@! dboxDigits)) (Val #d)) (Val #mant)) (Val #exp))
    {{ RET #(); ∃ dv' : decimalSlice, d ↦ dv' ∗ ownDigits dv' }}

end spec

end Perennial
