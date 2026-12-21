/- Exponents of table entries are tracked without overflow until bitLen bounds them. -/
module

public import Perennial.Proof.math.big.Karatsuba
public import Perennial.Proof.math.big.Compare

@[expose] public section

namespace Perennial.math.big

structure DivisorPower (b i : Nat) (n : w64) (ws : List w64) : Prop where
  normal : natNormalized ws
  first : i = 0 → ws.length ≤ 8
  exponent : ∃ k : Nat, 0 < k ∧ n = W64 k ∧ (natValue ws).toNat = b^k

variable {b i : Nat} {n : w64} {ws : List w64}

theorem DivisorPower.start (bb nd : w64) (h : bb.toNat = b ^ nd.toNat)
    (pos : 0 < nd.toNat) (norm : natNormalized ws) (val : (natValue ws).toNat = bb.toNat^8) :
    DivisorPower b 0 (nd*W64 8) ws := by
  refine ⟨norm,fun _ => normalized_fits ws 8 norm ?_,nd.toNat*8,by omega,by word,?_⟩
  · have lt := Nat.pow_lt_pow_left (show bb.toNat < 2^64 by word) (by decide : 8 ≠ 0)
    have hv : (natValue ws).toNat < (2^64)^8 := val ▸ lt
    have := natValue_nonneg ws
    unfold radix
    omega
  rw [val,h,Nat.pow_mul]

theorem DivisorEntry.square [GooseExts] {d : divisor} (e : DivisorEntry b i d ws)
    {rs : List w64} (norm : natNormalized rs) (val : natValue rs = natValue ws * natValue ws) :
    DivisorPower b (i+1) (W64 2 * d.ndigits') rs := by
  have := e.digits
  refine ⟨norm,by simp,d.ndigits'.toNat*2,by word,by word,?_⟩
  rw [val,Int.toNat_mul (natValue_nonneg _) (natValue_nonneg _),e.power,Nat.pow_mul,Nat.pow_two]

theorem DivisorPower.inc (e : DivisorPower b i n ws) (lo : 2 ≤ b)
    {rs : List w64} (len : rs.length = ws.length)
    (val : (natValue rs).toNat = (natValue ws).toNat * b) :
    DivisorPower b i (n+W64 1) rs := by
  obtain ⟨k,hk,eq,pow⟩ := e.exponent
  refine ⟨?_,fun h => len ▸ e.first h,k+1,by omega,by rw [eq]; word,?_⟩
  · have le : (natValue ws).toNat ≤ (natValue rs).toNat := by
      rw [val]; exact Nat.le_mul_of_pos_right _ (by omega)
    have := natValue_nonneg ws
    have := natValue_nonneg rs
    rcases List.eq_nil_or_concat rs with h | ⟨l,w,h⟩
    · simp [h,natNormalized]
    rw [List.concat_eq_append] at h
    subst rs
    have lt := natValue_lt_of_length_lt l ws e.normal (by simp at len; omega)
    rw [natValue_snoc] at le
    have := natValue_nonneg l
    have nz : w ≠ W64 0 := by
      intro zero; rw [zero,show uint.Z (W64 0) = 0 by rfl,Int.mul_zero,Int.add_zero] at le; omega
    simp [natNormalized]; exact nz
  rw [val,pow,Nat.pow_succ]

theorem DivisorPower.entry [GooseExts] (e : DivisorPower b i n ws)
    (lo : 2 ≤ b) (s : GoSlice) (bits : w64)
    (bl : sint.Z bits = if natValue ws = 0 then 0 else ((natValue ws).toNat.log2 : Int) + 1) :
    DivisorEntry b i ⟨s,bits,n⟩ ws := by
  obtain ⟨k,hk,eq,pow⟩ := e.exponent
  have ge : 2^k ≤ (natValue ws).toNat := by rw [pow]; exact Nat.pow_le_pow_left lo k
  have pos := Nat.two_pow_pos k
  rw [ite_eq_right (by omega)] at bl
  have le : k ≤ (natValue ws).toNat.log2 := by
    by_cases h : (natValue ws).toNat.log2 < k
    · have := (Nat.log2_lt (show (natValue ws).toNat ≠ 0 by omega)).mp h; omega
    omega
  have bound : k < 2^63 := by word
  refine ⟨?_,e.normal,e.first,?_,?_,bl⟩
  · intro h; rw [h,natValue] at ge; omega
  · change 0 < sint.Z n; word
  change (natValue ws).toNat = b^n.toNat
  rw [show n.toNat = k by word,pow]

end Perennial.math.big
