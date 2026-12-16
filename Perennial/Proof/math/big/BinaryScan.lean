/- Reading the exponent one bit at a time, skipping its leading one. -/
module

public import Perennial.Proof.math.big.BitUpdate

@[expose] public section

namespace Perennial.math.big

def highBit (v : w64) := v.toNat / 2^63

theorem highBit_test (v : w64) :
    v &&& W64 9223372036854775808 = W64 0 ↔ highBit v = 0 := by
  have h : v &&& W64 9223372036854775808 = W64 0 ↔ v.getLsbD 63 = false := by
    constructor
    · intro he
      have hb := congrArg (fun x : w64 => x.getLsbD 63) he
      simpa only [BitVec.getLsbD_and, show (W64 9223372036854775808).getLsbD 63 = true from rfl,
        Bool.and_true, show (W64 0).getLsbD 63 = false from rfl] using hb
    intro he
    rw [show W64 9223372036854775808 = W64 1 <<< W64 63 from rfl]
    apply BitVec.eq_of_getLsbD_eq_iff.mpr
    intro i hi
    rw [BitVec.getLsbD_and, mask_bit _ _ hi, show (W64 63).toNat = 63 from rfl]
    by_cases e : i = 63
    · subst i; rw [he]; rfl
    simp [e]
  rw [h]
  change v.toNat.testBit 63 = false ↔ _
  have := Nat.toNat_testBit v.toNat 63
  have := v.isLt
  unfold highBit
  cases he : v.toNat.testBit 63 <;> simp_all <;> omega

structure BinaryScan (target left : Nat) (v : w64) (e : Nat) : Prop where
  bound : left ≤ 64
  pos : 0 < e
  value : e * 2^64 + v.toNat = target * 2^(64-left)

namespace BinaryScan

theorem start (d shift : w64) (h : uint.Z shift < 64 ∧ 2^63 ≤ uint.Z d * 2^uint.nat shift ∧
    uint.Z d * 2^uint.nat shift < 2^64) :
    BinaryScan d.toNat (64 - (shift+W64 1).toNat) (d <<< (shift+W64 1)) 1 := by
  have hs : (shift+W64 1).toNat = shift.toNat + 1 ∧ shift.toNat < 64 := by word
  have lo : 2^63 ≤ d.toNat * 2^shift.toNat := by
    exact_mod_cast (show (2 : Int)^63 ≤ (d.toNat : Int) * 2^shift.toNat from h.2.1)
  have hi : d.toNat * 2^shift.toNat < 2^64 := by
    exact_mod_cast (show (d.toNat : Int) * 2^shift.toNat < 2^64 from h.2.2)
  refine ⟨by omega, by decide, ?_⟩
  rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hs.1,
    show 64 - (64 - (shift.toNat + 1)) = shift.toNat + 1 by omega, Nat.pow_succ 2 shift.toNat, ← Nat.mul_assoc]
  omega

theorem wordStart (hi : Nat) (d : w64) (hp : 0 < hi) :
    BinaryScan (hi * 2^64 + d.toNat) 64 d hi := by exact ⟨by decide, hp, by simp⟩

theorem step {n k e : Nat} {v : w64} (h : BinaryScan n k v e) (hk : 0 < k) :
    BinaryScan n (k-1) (v <<< W64 1) (e*2 + highBit v) := by
  have := h.bound
  have := h.pos
  refine ⟨by omega, by omega, ?_⟩
  rw [show 64-(k-1) = 64-k+1 by omega, Nat.pow_succ 2 (64-k), ← Nat.mul_assoc, ← h.value,
    BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show (W64 1).toNat = 1 from rfl]
  have := v.isLt
  unfold highBit
  omega

theorem finish {n e : Nat} {v : w64} (h : BinaryScan n 0 v e) : e = n := by
  have := h.value
  have := v.isLt
  omega

end BinaryScan

end Perennial.math.big
