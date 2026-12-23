/-
`internal.strconv.dboxFtoa64`'s spec.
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

/-- `dboxFtoa64(d, mant, exp, denorm)` for the exponent of a finite `float64` (`expOf n`): `d`,
whose slice has room for 20 digits, then holds some digits (which are not stated: that they are the
shortest ones that round to `mant * 2^exp` is not proved). -/
abbrev internal.strconv.dboxFtoa64.spec : Prop :=
  ∀ (d : Loc) (dv : decimalSlice) (xs : List w8) (mant : w64) (n : Nat) (denorm : Bool),
    20 ≤ xs.length → n < 2046 →
    {{ isPkgInit (PROP := IProp GF) pkg_id.internal.strconv ∗ d ↦ dv ∗ dv.d' ↦* xs }}
      (App (App (App (App (Val (@! dboxFtoa64)) (Val #d)) (Val #mant)) (Val #(expOf n)))
        (Val #denorm))
    {{ RET #(); ∃ dv' : decimalSlice, d ↦ dv' ∗ ownDigits dv' }}

end spec

end Perennial
