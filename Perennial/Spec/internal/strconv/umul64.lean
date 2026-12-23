/-
`internal.strconv.umul64`'s spec.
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

/-- `umul64(x, y)`, the 64-bit product of `x` and `y`: a word (which one is not stated: the callers
need only that it returns). -/
abbrev internal.strconv.umul64.spec : Prop :=
  ∀ (x y : w32),
    {{ (True : IProp GF) }}
      (App (App (Val (@! umul64)) (Val #x)) (Val #y))
    {{ (r : w64), RET #r; True }}

end spec

end Perennial
