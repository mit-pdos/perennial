/- Fixed-width digit strings for the recursive and single-word paths of convertWords. -/
module

public import Perennial.Proof.math.big.Parse

@[expose] public section

namespace Perennial.math.big

def fixedDigits (b : Nat) : Nat → Nat → List w8
  | 0, _ => []
  | k+1, x => fixedDigits b k (x/b) ++ [radixDigit (x%b)]

theorem fixedDigits_length (b k x : Nat) : (fixedDigits b k x).length = k := by
  induction k generalizing x <;> simp_all [fixedDigits]

theorem fixedDigits_zero (b k : Nat) : fixedDigits b k 0 = List.replicate k (W8 48) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [fixedDigits,Nat.zero_div,Nat.zero_mod,ih,List.replicate_succ']
    rfl

theorem fixedDigits_split (b h k x : Nat) :
    fixedDigits b (h+k) x =
      fixedDigits b h (x/b^k) ++ fixedDigits b k x := by
  induction k generalizing x with
  | zero => simp [fixedDigits]
  | succ k ih =>
    rw [← Nat.add_assoc,fixedDigits,ih,Nat.div_div_eq_div_mul,← Nat.pow_succ',
        fixedDigits,List.append_assoc]

theorem fixedDigits_mod (b k x : Nat) :
    fixedDigits b k (x % b^k) = fixedDigits b k x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [fixedDigits,fixedDigits,Nat.pow_succ',Nat.mod_mul_right_div_self,
      Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right _ _),ih]

theorem fixedDigits_division (b h k x q r : Nat) (eq : x = q * b^k + r) (lt : r < b^k) :
    fixedDigits b (h+k) x = fixedDigits b h q ++ fixedDigits b k r := by
  have pos : 0 < b^k := by omega
  have div : x/b^k = q := by
    rw [eq,Nat.add_comm,Nat.add_mul_div_right _ _ pos,Nat.div_eq_of_lt lt,Nat.zero_add]
  have rem : x%b^k = r := by
    rw [eq,Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt lt]
  rw [fixedDigits_split,div,← fixedDigits_mod b k x,rem]

theorem radixMagnitude_fit (b x k : Nat) (lo : 2 ≤ b) (fit : x < b^k) (pos : 0 < k) :
    (radixMagnitude b x).length ≤ k ∧
    fixedDigits b k x =
      List.replicate (k-(radixMagnitude b x).length) (W8 48) ++ radixMagnitude b x := by
  induction k generalizing x with
  | zero => omega
  | succ k ih =>
    rw [fixedDigits,radixMagnitude]
    split
    next h =>
      rw [Nat.pow_succ] at fit
      have small := (Nat.div_lt_iff_lt_mul (show 0 < b by omega)).mpr fit
      have kp : 0 < k := by
        by_cases e : 0 < k
        · exact e
        rw [show k = 0 by omega,Nat.pow_zero,Nat.one_mul] at fit; omega
      obtain ⟨le,eq⟩ := ih _ small kp
      simp only [List.length_append,List.length_cons,List.length_nil,Nat.succ_sub_succ_eq_sub,eq,
        List.append_assoc]
      exact ⟨by omega,trivial⟩
    next h =>
      have lt : x < b := by omega
      rw [Nat.div_eq_of_lt lt,Nat.mod_eq_of_lt lt,fixedDigits_zero]
      simp

theorem radixMagnitude_nonzero (b x : Nat) (lo : 2 ≤ b) (hi : b ≤ 62) (pos : 0 < x) :
    ∃ d ds, radixMagnitude b x = d :: ds ∧ d ≠ W8 48 := by
  rw [radixMagnitude]
  split
  next h =>
    obtain ⟨d,ds,eq,nz⟩ := radixMagnitude_nonzero b (x/b) lo hi (Nat.div_pos h.2 (by omega))
    rw [eq]; exact ⟨d,ds ++ [radixDigit (x%b)],rfl,nz⟩
  next h =>
    refine ⟨radixDigit x,[],rfl,?_⟩
    intro eq
    have hx := digitCode_radixDigit (base := b) (d := x) hi (by omega)
    rw [eq,show digitCode b (W8 48) = 0 by rfl] at hx; omega
termination_by x
decreasing_by exact Nat.div_lt_self pos (by omega)

/-- The suffix starting at i has been written. Only the low i digits of q remain. -/
structure DigitBuffer (b : Nat) (target : GoString) (i q : Nat) (bs : GoString) : Prop where
  index : i ≤ bs.length
  value : target = fixedDigits b i q ++ bs.drop i

variable {b i x q r k : Nat} {target bs : GoString}

theorem DigitBuffer.start (b x : Nat) (bs : GoString) :
    DigitBuffer b (fixedDigits b bs.length x) bs.length x bs := by
  exact ⟨Nat.le_refl _,by simp⟩

theorem DigitBuffer.store (s : DigitBuffer b target (i+1) x bs) :
    DigitBuffer b target i (x/b) (bs.set i (radixDigit (x%b))) := by
  have := s.index
  refine ⟨by simp; omega,?_⟩
  rw [s.value,fixedDigits,List.append_assoc,List.set_eq_take_append_cons_drop,ite_eq_left (by omega)]
  rw [List.drop_append_of_le_length (by simp; omega)]
  simp

theorem DigitBuffer.chunk (lo : 2 ≤ b) (s : DigitBuffer b target (i+1) (q*b^(k+1)+r) bs) :
    DigitBuffer b target i (q*b^k + r/b) (bs.set i (radixDigit (r%b))) := by
  have t := s.store
  rw [Nat.pow_succ,← Nat.mul_assoc,Nat.mul_comm (q*b^k) b,Nat.mul_add_div (by omega : 0 < b),
    Nat.mul_add_mod] at t
  exact t

theorem DigitBuffer.finish (s : DigitBuffer b target 0 q bs) : bs = target := by
  simpa [fixedDigits] using s.value.symm

theorem DigitBuffer.doneChunk (s : DigitBuffer b target i (q*b^k + r) bs)
    (lt : r < b^k) (done : k = 0 ∨ i = 0) : DigitBuffer b target i q bs := by
  rcases done with rfl|rfl
  · rw [Nat.pow_zero] at lt
    simpa [show r = 0 by omega] using s
  exact ⟨Nat.zero_le _,by simp [fixedDigits,s.finish]⟩

theorem DigitBuffer.pad (s : DigitBuffer b target (i+1) 0 bs) :
    DigitBuffer b target i 0 (bs.set i (W8 48)) := by
  have h := s.store
  rw [Nat.zero_div,Nat.zero_mod] at h
  exact h

theorem DigitBuffer.high (s : DigitBuffer b target (i+k) x bs)
    (eq : x = q*b^k+r) (lt : r < b^k) :
    DigitBuffer b target i q (bs.take i ++ fixedDigits b k r ++ bs.drop (i+k)) := by
  have := s.index
  refine ⟨by simp [fixedDigits_length]; omega,?_⟩
  rw [s.value,fixedDigits_division b i k x q r eq lt,List.append_assoc,List.append_assoc]
  have hl : (bs.take i).length = i := by simp; omega
  rw [List.drop_append_of_le_length (by omega)]
  simp

end Perennial.math.big
