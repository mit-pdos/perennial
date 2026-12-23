/-
`internal.strconv.dboxFtoa`'s spec.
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

/-- `dboxFtoa(d, mant, exp, denorm, 64)`: as `dboxFtoa64`. (A `bitSize` of 32 is not covered.) -/
abbrev internal.strconv.dboxFtoa.spec : Prop :=
  ∀ (d : Loc) (dv : decimalSlice) (xs : List w8) (mant : w64) (n : Nat) (denorm : Bool),
    20 ≤ xs.length → n < 2046 →
    {{ isPkgInit (PROP := IProp GF) pkg_id.internal.strconv ∗ d ↦ dv ∗ dv.d' ↦* xs }}
      (App (App (App (App (App (Val (@! dboxFtoa)) (Val #d)) (Val #mant)) (Val #(expOf n)))
        (Val #denorm)) (Val #(W64 64)))
    {{ RET #(); ∃ dv' : decimalSlice, d ↦ dv' ∗ ownDigits dv' }}

end spec

end Perennial
