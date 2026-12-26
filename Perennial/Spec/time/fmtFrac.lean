/-
`time.fmtFrac`'s spec.
-/
module

public import Perennial.Proof.time.DurationText

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : time.Assumptions]

/-- `fmtFrac(buf, v, prec)` writes the fraction `(v % 10^prec) / 10^prec` (`time.fracText`: `.` and its digits, zeros at the end dropped,
nothing when it is zero) at the end of `buf`, which has room for `prec + 1` bytes. It returns the index of its first byte, and `v / 10^prec`. -/
abbrev time.fmtFrac.spec : Prop :=
  ∀ (a : GoSlice) (xs : List w8) (v prec : w64), 0 ≤ sint.Z prec → sint.Z prec < xs.length →
    {{ (a ↦* xs : IProp GF) }}
      (App (App (App (Val (@! time.fmtFrac)) (Val #a)) (Val #v)) (Val #prec))
    {{ (nw nv : w64) (ys : List w8), RET (PairV #nw #nv); a ↦* ys ∗
        ⌜ys.length = xs.length ∧ sint.Z nw = xs.length - (time.fracText (uint.nat v) (sint.nat prec)).length ∧
          ys.drop (sint.nat nw) = time.fracText (uint.nat v) (sint.nat prec) ∧
          uint.nat nv = uint.nat v / 10 ^ sint.nat prec⌝ }}

end spec

end Perennial
