/-
The proof of `math/big.maxPow`.
-/
module

public import Perennial.Spec.math.big.maxPow

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : math.big.Assumptions]

theorem math.big.maxPow.wp_proof :
    math.big.maxPow.spec (GF := GF) (hG := hG) := fun b hb => by
  wp_start
  wp_auto
  rw [ite_eq_right (show uint.Z b ≠ 0 by word)]
  wp_auto
  let max := W64 (2^64-1) / b
  ihave HI : (∃ p n : w64, "p" ∷ p_ptr ↦ p ∗ "n" ∷ n_ptr ↦ n ∗
      "b" ∷ b_ptr ↦ b ∗ "max" ∷ max_ptr ↦ max ∗
      "%hi" ∷ ⌜0 < n.toNat ∧ n.toNat < 64 ∧ p.toNat = b.toNat^n.toNat⌝ : IProp GF)
      $$ [p n b max]
  · iexists b,W64 1; unfold max; iframe; ipureintro
    exact ⟨by decide, by decide, (Nat.pow_one _).symm⟩
  wp_for HI
  have test : uint.Z p ≤ uint.Z max ↔ p.toNat*b.toNat < 2^64 := by
    unfold uint.Z max
    rw [Int.ofNat_le, BitVec.toNat_udiv, Nat.le_div_iff_mul_le (by omega),
      show (W64 (2^64-1)).toNat = 2^64-1 from rfl]
    omega
  have step : p.toNat*b.toNat = b.toNat^(n.toNat+1) := by rw [hi.2.2,Nat.pow_succ]
  by_cases le : uint.Z p ≤ uint.Z max
  · rw [decide_eq_true le,ite_eq_left rfl]
    wp_auto
    wp_for_post; iframe
    iexists p*b,n+W64 1; iframe
    ipureintro
    have lt := test.mp le
    have small : n.toNat+1 < 64 := by
      apply Nat.lt_of_not_ge; intro hn
      have lo := Nat.pow_le_pow_right (by decide : 0 < 2) hn
      have lo' := Nat.pow_le_pow_left hb (n.toNat+1)
      omega
    rw [show (n+W64 1).toNat = n.toNat+1 by word,BitVec.toNat_mul,Nat.mod_eq_of_lt lt]
    exact ⟨by omega,small,step⟩
  rw [decide_eq_false le,ite_eq_right (by decide),ite_eq_right (by decide)]
  wp_auto
  iapply HΦ; ipureintro
  exact ⟨hi.1,hi.2.1,hi.2.2,by omega⟩

end proof

end Perennial
