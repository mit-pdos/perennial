/-
`math/big.fnorm`'s spec.
-/
module

public import Perennial.Proof.math.big.Vector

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

/-- Normalize the mantissa in place. The returned shift puts the leading one
at the top of the last word without discarding any significant bits. -/
abbrev math.big.fnorm.spec : Prop :=
  ∀ (m : GoSlice) (ws : List w64), 0 < ws.length → natNormalized ws →
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ m ↦* ws }}
      (App (Val (@! fnorm)) (Val #m))
    {{ (s : w64), RET #s; ∃ rs : List w64, m ↦* rs ∗
      ⌜s.toNat < 64 ∧ natValue rs = natValue ws * 2^s.toNat ∧
        radix rs.length ≤ 2 * natValue rs⌝ }}

end spec

end Perennial
