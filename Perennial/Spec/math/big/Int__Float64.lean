/-
`math/big.Int.Float64`'s spec.
-/
module

public import Perennial.Proof.math.big.IntegerBinary64

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : math.big.Assumptions]

/-- Convert to binary64 and return the rounding direction. The bit length
must fit in the signed exponent of Go's temporary Float. -/
abbrev math.big.Int.Float64.spec : Prop :=
  ∀ (p : Loc) (x : _root_.Int), x.natAbs.log2+1 < 2^31 →
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ math.big.ownInt p x }}
      (App (Val (p @!! go.GoType.PointerType math.big.Int'.ty @!! go!"Float64")) (Val #()))
    {{ (f : w64) (acc : w8), RET (PairV #f #acc); math.big.ownInt p x ∗
      ⌜math.big.integerFloat64 x f acc⌝ }}

end spec

end Perennial
