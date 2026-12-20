/-
`math/big.nat.itoa`'s spec.
-/
module

public import Perennial.Proof.math.big.BinaryLength
public import Perennial.Proof.math.big.TextOutput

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

/-- Packed bases use an exactly representable bit count. For the other
bases the buffer estimate is verified through 4096 bits. Only base ten
uses the shared cache, so it is restricted to eight words. -/
def math.big.textDomain (m : Nat) (base : w64) : Prop :=
  (math.big.packedRadix base.toNat ∧ m.log2 + 1 ≤ 2^53) ∨
  ((2 ≤ sint.Z base ∧ sint.Z base ≤ 62) ∧
    (m < 2^512 ∨ (base ≠ W64 10 ∧ m.log2 + 1 ≤ 4096)))

theorem math.big.textDomain.bounds {m : Nat} {base : w64} (h : math.big.textDomain m base) :
    2 ≤ sint.Z base ∧ sint.Z base ≤ 62 := by
  rcases h with ⟨packed, _⟩ | ⟨valid, _⟩
  · exact packed.bounds.1
  · exact valid

/-- Convert a normalized magnitude to signed digits. -/
abbrev math.big.nat.itoa.spec : Prop :=
  ∀ (m : Nat) (base : w64), math.big.textDomain m base →
    math.big.magnitudeTextAt (GF := GF) (hG := hG) m base

end spec

end Perennial
