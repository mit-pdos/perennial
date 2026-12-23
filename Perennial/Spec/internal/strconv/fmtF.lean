/-
`internal.strconv.fmtF`'s spec.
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

/-- `fmtF(dst, neg, d, prec)`, the `%f` format of the digits `d`, for any `prec`: `dst` with some
bytes after it (`appendedTo`; which ones is not stated). -/
abbrev internal.strconv.fmtF.spec : Prop :=
  ∀ (dst : GoSlice) (bs : List w8) (neg : Bool) (dv : decimalSlice) (prec : w64),
    {{ (dst ↦* bs ∗ ownSliceCap w8 dst (DFrac.own 1) ∗ ownDigits dv : IProp GF) }}
      (App (App (App (App (Val (@! fmtF)) (Val #dst)) (Val #neg)) (Val #dv)) (Val #prec))
    {{ (dst' : GoSlice), RET #dst'; appendedTo dst bs dst' }}

end spec

end Perennial
