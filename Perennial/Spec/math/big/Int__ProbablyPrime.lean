/- Specification of `math/big.Int.ProbablyPrime`. -/
module

public import Perennial.Proof.math.big.Primality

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

open math.big in
/-- The small-prime table, divisibility filters, Miller–Rabin rounds and Lucas test.
Require the Lucas search to stay within Go’s limit when reached.
No probability distribution is assumed for the drawn bases. -/
abbrev math.big.Int.ProbablyPrime.spec : Prop :=
  ∀ (p : Loc) (x : _root_.Int) (reps : w64), 0 ≤ sint.Z reps → probableSafe x →
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ ownInt p x }}
      (App (Val (p @!! go.GoType.PointerType Int'.ty @!! go!"ProbablyPrime")) (Val #reps))
    {{ (b : Bool), RET #b; ownInt p x ∗ ⌜probableResult x (sint.nat (reps+W64 1)) b⌝ }}

end spec

end Perennial
