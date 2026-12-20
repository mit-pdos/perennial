/-
The proof of `math/big.divWW`.
-/
module

public import Perennial.Spec.math.big.divWW
public import Perennial.Spec.math.big.nlz
public import Perennial.Proof.math.big.Product
public import Perennial.Proof.math.bits.Division
public import Perennial.Spec.math.bits.Mul
public import Perennial.Spec.math.bits.Add
public import Perennial.Spec.math.bits.Sub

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

theorem math.big.divWW.wp_proof
    (wp_Mul : math.bits.Mul.spec (GF := GF) (hG := hG))
    (wp_Add : math.bits.Add.spec (GF := GF) (hG := hG))
    (wp_Sub : math.bits.Sub.spec (GF := GF) (hG := hG))
    (wp_nlz : math.big.nlz.spec (GF := GF) (hG := hG)) :
    math.big.divWW.spec (GF := GF) (hG := hG) := fun x₁ x₀ y m hy hm => by
  wp_start
  wp_auto
  wp_apply wp_nlz y as %s %hs
  rcases hs with ⟨hz, -⟩ | hs
  · exfalso; word
  have sc := math.bits.scale_division x₁ x₀ y s hy hs
  have hm := reciprocal_at hm hs
  wp_if_destruct
  focus
    let u := x₁
    let v := x₀
    let d := y
    have z (x : w64) : x <<< W64 0 = x := by simp
    have h : x₀ >>> (W64 64 - W64 0) = W64 0 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      exact Nat.div_eq_of_lt x₀.isLt
    rw [h, z, z, z, show x₁ ||| W64 0 = x₁ by simp] at sc
    rw [z] at hm
  rotate_left
  focus
    let u := x₁ <<< s ||| x₀ >>> (W64 64 - s)
    let v := x₀ <<< s
    let d := y <<< s
  all_goals
    wp_apply wp_Mul m u
    wp_apply wp_Add (m * u) v (W64 0) (by decide) as %low %c %ha
    wp_apply wp_Add _ u c ha.1 as %q %f %hq
    wp_apply wp_Mul d q
    wp_apply wp_Sub v (d * q) (W64 0) (by decide) as %r₀ %b %hs₀
    wp_apply wp_Sub u _ b hs₀.1 as %r₁ %g %hs₁
    have hres := reciprocal_step u v d m _ _ low c q f _ _ r₀ b r₁ g sc.fits hm
      (split_product m u) ha.2 hq.2 (split_product d q) hs₀.2 hs₁.2
    wp_if_destruct
    focus
      let qq := q
      let rr := r₀
      have he : uint.Z u * 2^64 + uint.Z v = uint.Z qq * uint.Z d + uint.Z rr := by
        simpa only [show uint.Z (W64 0) = 0 from rfl, Int.zero_mul, Int.zero_add] using hres.1
    rotate_left
    focus
      let qq := q + W64 1
      let rr := r₀ - d
      have he := correct_high u v d q r₁ r₀ sc.fits hres.1 hres.2 Hif
    all_goals
      wp_if_destruct
      · have hd : uint.Z d ≤ uint.Z rr := Hif
        have hlast := correct_digit u v d qq _ sc.fits he hd
        rw [← show uint.Z (rr - d) = uint.Z rr - uint.Z d by word] at hlast
        iapply HΦ
        ipureintro
        have hn : 2^63 ≤ uint.Z d := sc.norm
        exact sc.unscale _ (rr - d) hlast (by word)
      iapply HΦ
      ipureintro
      exact sc.unscale qq rr he (Int.lt_of_not_ge Hif)

end proof

end Perennial
