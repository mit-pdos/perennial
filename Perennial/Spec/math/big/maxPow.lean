/-
`math/big.maxPow`'s spec.
-/
module

public import Perennial.Proof.math.big.Base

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

/-- Largest power of b that fits in a word, with its exponent. -/
abbrev math.big.maxPow.spec : Prop :=
  ∀ b : w64, 2 ≤ b.toNat →
    {{ (True : IProp GF) }}
      (App (Val (@! maxPow)) (Val #b))
    {{ (p n : w64), RET (PairV #p #n);
      ⌜0 < n.toNat ∧ n.toNat < 64 ∧ p.toNat = b.toNat^n.toNat ∧ 2^64 ≤ b.toNat^(n.toNat+1)⌝ }}

end spec

end Perennial
