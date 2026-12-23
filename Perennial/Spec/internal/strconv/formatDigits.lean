/-
`internal.strconv.formatDigits`'s spec.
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

/-- `formatDigits(dst, shortest, neg, digs, prec, 'f')`: `dst` with some bytes after it
(`appendedTo`; which ones is not stated). (Other formats are not covered.) -/
abbrev internal.strconv.formatDigits.spec : Prop :=
  ∀ (dst : GoSlice) (bs : List w8) (shortest neg : Bool) (dv : decimalSlice) (prec : w64),
    {{ (dst ↦* bs ∗ ownSliceCap w8 dst (DFrac.own 1) ∗ ownDigits dv : IProp GF) }}
      (App (App (App (App (App (App (Val (@! formatDigits)) (Val #dst)) (Val #shortest))
        (Val #neg)) (Val #dv)) (Val #prec)) (Val #(W8 102)))
    {{ (dst' : GoSlice), RET #dst'; appendedTo dst bs dst' }}

end spec

end Perennial
