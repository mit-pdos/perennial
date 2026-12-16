/- Collect digits in machine words. Packed chunks are in input order until Reverse. -/
module

public import Perennial.Proof.math.big.Parse

@[expose] public section

namespace Perennial.math.big

structure GroupSize (b n bn : w64) : Prop where
  base : 2 ≤ b.toNat
  pos : 0 < n.toNat
  bound : n.toNat ≤ 64
  power : b.toNat ^ n.toNat = if bn = W64 0 then 2^64 else bn.toNat
  packed : bn = W64 0 → b.toNat = 2^(64 / n.toNat)

theorem GroupSize.ordinary {b n bn : w64} (base : 2 ≤ b.toNat)
    (pos : 0 < n.toNat) (bound : n.toNat < 64) (pow : bn.toNat = b.toNat ^ n.toNat) :
    GroupSize b n bn := by
  have nz : bn ≠ W64 0 := by
    have := Nat.pow_pos (n := n.toNat) (show 0 < b.toNat by omega)
    intro h; rw [h] at pow; word
  exact ⟨base,pos,by omega,by rw [ite_eq_right nz,pow],fun h => False.elim (nz h)⟩

def groupValue (bn : w64) (ws : List w64) :=
  natValue (if bn = W64 0 then ws.reverse else ws)

structure ScanGroup (b n bn i di : w64) (ws : List w64) (a : DigitRun) : Prop where
  index : i.toNat < n.toNat
  small : di.toNat < b.toNat ^ i.toNat
  size : bn = W64 0 → ws.length + i.toNat ≤ a.digits
  normal : bn ≠ W64 0 → natNormalized ws
  value : a.value = groupValue bn ws * (uint.Z b)^i.toNat + uint.Z di

variable {b n bn i di : w64} {ws : List w64} {a : DigitRun}

theorem ScanGroup.skip (s : ScanGroup b n bn i di ws a) :
    ScanGroup b n bn i di ws a.skip := ⟨s.index,s.small,s.size,s.normal,s.value⟩

theorem GroupSize.fits (g : GroupSize b n bn) {k : Nat} (hk : k ≤ n.toNat) :
    b.toNat^k ≤ 2^64 := by
  refine Nat.le_trans (Nat.pow_le_pow_right (by have := g.base; omega) hk) ?_
  rw [g.power]; split <;> word

theorem ScanGroup.step (g : GroupSize b n bn) (s : ScanGroup b n bn i di ws a)
    (d : w64) (hd : d.toNat < b.toNat) :
    (di*b + d).toNat < b.toNat ^ (i.toNat+1) ∧
    (a.push b.toNat d.toNat).value =
      groupValue bn ws * (uint.Z b)^(i.toNat+1) + uint.Z (di*b + d) := by
  have lt : di.toNat*b.toNat + d.toNat < b.toNat^(i.toNat+1) := by
    rw [Nat.pow_succ]
    have le := Nat.mul_le_mul_right b.toNat s.small
    rw [Nat.succ_mul] at le
    omega
  have fits := Nat.lt_of_lt_of_le lt (g.fits s.index)
  have eq : (di*b+d).toNat = di.toNat*b.toNat + d.toNat := by
    rw [BitVec.toNat_add,BitVec.toNat_mul,Nat.mod_eq_of_lt (show di.toNat*b.toNat < 2^64 by omega),Nat.mod_eq_of_lt fits]
  refine ⟨eq.symm ▸ lt,?_⟩
  simp only [DigitRun.push,s.value,uint.Z,eq,Int.natCast_add,Int.natCast_mul,Int.pow_succ,
    Int.add_mul,Int.mul_assoc,Int.add_assoc]

theorem ScanGroup.partialStep (g : GroupSize b n bn) (s : ScanGroup b n bn i di ws a)
    (d : w64) (hd : d.toNat < b.toNat) (more : i + W64 1 ≠ n) :
    ScanGroup b n bn (i+W64 1) (di*b+d) ws (a.push b.toNat d.toNat) := by
  have := g.bound
  have := s.index
  have inc : (i+W64 1).toNat = i.toNat+1 := by word
  obtain ⟨lt,val⟩ := s.step g d hd
  refine ⟨by word,by rw [inc]; exact lt,?_,s.normal,by rw [inc]; exact val⟩
  intro hz
  have := s.size hz
  simp only [DigitRun.push,inc]; omega

theorem ScanGroup.flush (g : GroupSize b n bn) (s : ScanGroup b n bn i di ws a)
    (d : w64) (hd : d.toNat < b.toNat) (full : i + W64 1 = n)
    (rs : List w64) (packed : bn = W64 0 → rs = ws ++ [di*b+d])
    (ordinary : bn ≠ W64 0 → natNormalized rs ∧
      natValue rs = natValue ws * uint.Z bn + uint.Z (di*b+d)) :
    ScanGroup b n bn (W64 0) (W64 0) rs (a.push b.toNat d.toNat) := by
  have := g.bound
  have := s.index
  have inc : i.toNat+1 = n.toNat := by word
  refine ⟨g.pos,by rw [show (W64 0).toNat = 0 by decide,Nat.pow_zero]; decide,?_,fun h => (ordinary h).1,?_⟩
  · intro hz
    have := s.size hz
    simp only [DigitRun.push,packed hz,List.length_append,List.length_cons,List.length_nil]
    word
  rw [(s.step g d hd).2,inc,show (W64 0).toNat = 0 by decide,Int.pow_zero,Int.mul_one,
    show uint.Z (W64 0) = 0 by decide,Int.add_zero]
  by_cases z : bn = W64 0
  · have pow : (uint.Z b)^n.toNat = 2^64 := by
      unfold uint.Z; exact_mod_cast (g.power.trans (ite_eq_left z))
    simp only [groupValue,ite_eq_left z,packed z,List.reverse_append,List.reverse_singleton,
      List.cons_append,List.nil_append,natValue,pow]
    rw [Int.mul_comm,Int.add_comm]
  have pow : (uint.Z b)^n.toNat = uint.Z bn := by
    unfold uint.Z; exact_mod_cast (g.power.trans (ite_eq_right z))
  simp only [groupValue,ite_eq_right z,pow,(ordinary z).2]

theorem ScanGroup.ordinaryEnd (g : GroupSize b n bn) (s : ScanGroup b n bn i di ws a)
    (nz : bn ≠ W64 0) :
    a.value = natValue ws * uint.Z (b^sint.nat i) + uint.Z di := by
  have := s.index
  have := g.bound
  have lt : b.toNat ^ i.toNat < 2^64 := by
    have le := Nat.pow_le_pow_right (show 0 < b.toNat by have := g.base; omega) (Nat.le_of_lt s.index)
    rw [g.power,ite_eq_right nz] at le; word
  rw [s.value,groupValue,ite_eq_right nz,show sint.nat i = i.toNat by word]
  simp only [uint.Z,BitVec.toNat_pow,Nat.mod_eq_of_lt lt,Int.natCast_pow]

theorem ScanGroup.packedEnd (g : GroupSize b n bn) (s : ScanGroup b n bn i di ws a)
    (z : bn = W64 0) (shift : w64) (sh : shift.toNat = (n.toNat-i.toNat)*(64/n.toNat)) :
    natValue (ws ++ [di * b^sint.nat (n-i)]).reverse / 2^shift.toNat = a.value := by
  have := s.index
  have := g.bound
  let k := n.toNat - i.toNat
  have pow : b.toNat ^ i.toNat * b.toNat ^ k = 2^64 := by
    rw [← Nat.pow_add,show i.toNat + k = n.toNat by unfold k; omega,g.power,ite_eq_left z]
  have lt : di.toNat * b.toNat^k < 2^64 := by
    rw [← pow]
    exact Nat.mul_lt_mul_of_pos_right s.small (Nat.pow_pos (by have := g.base; omega))
  have eq : uint.Z (di * b^sint.nat (n-i)) = uint.Z di * (uint.Z b)^k := by
    rw [show sint.nat (n-i) = k by unfold k; word]
    simp only [uint.Z,BitVec.toNat_mul,BitVec.toNat_pow,Nat.mul_mod_mod,
      Nat.mod_eq_of_lt lt,Int.natCast_mul,Int.natCast_pow]
  have denom : (2:Int)^shift.toNat = (uint.Z b)^k := by
    rw [sh,Nat.mul_comm,Int.pow_mul]
    unfold uint.Z k; rw [g.packed z,Int.natCast_pow]; rfl
  have pow' : (uint.Z b)^i.toNat * (uint.Z b)^k = 2^64 := by
    unfold uint.Z; exact_mod_cast pow
  simp only [List.reverse_append,List.reverse_singleton,List.cons_append,List.nil_append,
    natValue,s.value,groupValue,ite_eq_left z,eq,denom]
  rw [← pow',Int.mul_comm _ (natValue _),← Int.mul_assoc,Int.add_comm,← Int.add_mul,
    Int.mul_ediv_cancel _ (by rw [← denom]; exact Int.ne_of_gt (Int.pow_pos (by decide : (0:Int) < 2)))]

end Perennial.math.big
