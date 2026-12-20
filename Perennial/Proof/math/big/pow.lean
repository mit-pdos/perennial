/-
The proof of `math/big.pow`.
-/
module

public import Perennial.Spec.math.big.pow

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

omit [GooseExts] [GooseSemantics] [GooseInterp] go_gctx in
private theorem word_square_power (x : w64) (k : Nat) : (x*x)^k = x^(2*k) := by
  induction k with
  | zero => simp [BitVec.pow_zero]
  | succ k ih =>
    rw [BitVec.pow_succ,ih,Nat.mul_succ,BitVec.pow_succ,BitVec.pow_succ,BitVec.mul_assoc]

theorem math.big.pow.wp_proof :
    math.big.pow.spec (GF := GF) (hG := hG) := fun x n => by
  wp_start
  wp_auto
  ihave HI : (∃ p b k : w64, "p" ∷ p_ptr ↦ p ∗ "x" ∷ x_ptr ↦ b ∗ "n" ∷ n_ptr ↦ k ∗
      "%hi" ∷ ⌜p * b^(sint.nat k) = x^(sint.nat n)⌝ : IProp GF) $$ [p x n]
  · iexists W64 1,x,n; iframe; ipureintro; exact BitVec.one_mul _
  wp_for HI
  by_cases pos : sint.Z (W64 0) < sint.Z k
  · rw [decide_eq_true pos,ite_eq_left rfl]
    wp_auto
    have shift : sint.nat (BitVec.sshiftRight' k (W64 1)) = (sint.Z k / 2).toNat := by
      simp only [sint.nat,sint.Z,BitVec.toInt_sshiftRight',Int.shiftRight_eq_div_pow]; rfl
    have low : (k &&& W64 1).toNat = k.toNat % 2 := by
      rw [BitVec.toNat_and,show (W64 1).toNat = 1 from rfl,Nat.and_one_is_mod]
    wp_if_destruct
    all_goals wp_for_post; iframe
    · iexists p,b*b,BitVec.sshiftRight' k (W64 1)
      iframe; ipureintro
      rw [word_square_power, show 2*sint.nat (BitVec.sshiftRight' k (W64 1)) = sint.nat k by rw [shift]; word]
      exact hi
    iexists p*b,b*b,BitVec.sshiftRight' k (W64 1)
    iframe; ipureintro
    rw [word_square_power,BitVec.mul_assoc,BitVec.mul_comm b,← BitVec.pow_succ,
        show 2*sint.nat (BitVec.sshiftRight' k (W64 1))+1 = sint.nat k by rw [shift]; word]
    exact hi
  rw [decide_eq_false pos,ite_eq_right (by decide),ite_eq_right (by decide)]
  wp_auto
  rw [show sint.nat k = 0 by word,BitVec.pow_zero,BitVec.mul_one] at hi
  rw [hi]; iapply HΦ; ipureintro; trivial

end proof

end Perennial
