/-
The proof of `math.bits.RotateLeft64`.
-/
module

public import Perennial.Spec.math.bits.RotateLeft64

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

namespace math.bits

/-- `x<<s | x>>(64-s)` is the rotation by `s`, for `s < 64` (`x >> 64` is `0`). -/
theorem rotl64_shifts (x : w64) (s : w64) (hs : s.toNat < 64) :
    (x <<< s ||| x >>> (W64 64 - s)) = x.rotateLeft s.toNat := by
  have h64 : (W64 64 - s).toNat = 64 - s.toNat := by
    rw [BitVec.toNat_sub]; simp; omega
  rw [BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', h64, BitVec.rotateLeft_def,
    Nat.mod_eq_of_lt hs]

theorem and63_toNat (k : w64) : (k &&& W64 63).toNat = k.toNat % 64 := by
  rw [BitVec.toNat_and]
  show k.toNat &&& 63 = k.toNat % 64
  exact Nat.and_two_pow_sub_one_eq_mod k.toNat 6

end math.bits

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : math.bits.Assumptions]

theorem math.bits.RotateLeft64.wp_proof : math.bits.RotateLeft64.spec (GF := GF) (hG := hG) :=
    fun x k => by
  wp_start
  wp_auto
  have hs : (k &&& W64 63).toNat < 64 := by rw [math.bits.and63_toNat]; omega
  rw [math.bits.rotl64_shifts x _ hs, math.bits.and63_toNat]
  wp_end

end proof

end Perennial
