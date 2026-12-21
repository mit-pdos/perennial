/- The pending word and remaining input in the power-of-two path of nat.itoa. -/
module

public import Perennial.Proof.math.big.Radix

@[expose] public section

namespace Perennial.math.big

def remainingText (b x : Nat) : GoString :=
  if x = 0 then [] else radixMagnitude b x

theorem remainingText_succ (b x : Nat) (lo : 2 ≤ b) (pos : 0 < x) :
    remainingText b x = remainingText b (x/b) ++ [radixDigit (x%b)] := by
  rw [remainingText,ite_eq_right (by omega),radixMagnitude,remainingText]
  by_cases big : b ≤ x
  · rw [dite_eq_left ⟨by omega,big⟩,ite_eq_right (Nat.ne_of_gt (Nat.div_pos big (by omega)))]
  rw [dite_eq_right (fun h => big h.2),Nat.div_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  rfl

structure TextBuffer (b start : Nat) (target : GoString) (i : w64) (x : Nat) (bs : GoString) : Prop where
  index : i.toNat ≤ bs.length
  room : i.toNat = start + (remainingText b x).length
  value : target = remainingText b x ++ bs.drop i.toNat

variable {b start : Nat} {target bs : GoString} {i : w64} {x : Nat}

theorem TextBuffer.step (s : TextBuffer b start target i x bs) (lo : 2 ≤ b) (pos : 0 < x) :
    0 < i.toNat ∧ TextBuffer b start target (i-W64 1) (x/b)
      (bs.set (i-W64 1).toNat (radixDigit (x%b))) := by
  obtain ⟨index,room,val⟩ := s
  rw [remainingText_succ _ _ lo pos,List.length_append,List.length_singleton] at room
  have dec : (i-W64 1).toNat + 1 = i.toNat := by word
  refine ⟨by omega,by simp; omega,by omega,?_⟩
  rw [val,remainingText_succ _ _ lo pos,List.append_assoc,List.set_eq_take_append_cons_drop,
    ite_eq_left (by omega),List.drop_append_of_le_length (by simp; omega),dec]
  simp

def pending (w : w64) (n : Nat) (xs : List w64) : Nat :=
  w.toNat + 2^n * (natValue xs).toNat

theorem pending_word (w : w64) (xs : List w64) :
    pending w 64 xs = (natValue (w::xs)).toNat := by
  rw [natValue,Int.toNat_add (by word) (Int.mul_nonneg (by decide) (natValue_nonneg _)),
    Int.toNat_mul (by decide) (natValue_nonneg _)]
  simp [pending,uint.Z]

theorem pending_full (w : w64) (n d : Nat) (xs : List w64) (le : d ≤ n) :
    pending w n xs % 2^d = w.toNat % 2^d ∧
    pending w n xs / 2^d = pending (w >>> d) (n-d) xs := by
  have eq : 2^n = 2^d * 2^(n-d) := by rw [← Nat.pow_add,Nat.add_sub_of_le le]
  unfold pending
  rw [eq,Nat.mul_assoc,Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ (Nat.two_pow_pos d)]
  simp [Nat.shiftRight_eq_div_pow]

theorem pending_cross (w v : w64) (n d : Nat) (xs : List w64)
    (small : w.toNat < 2^n) (lt : n < d) (le : d ≤ 64) :
    pending w n (v::xs) % 2^d = (w ||| (v <<< n)).toNat % 2^d ∧
    pending w n (v::xs) / 2^d = pending (v >>> (d-n)) (64-(d-n)) xs := by
  have h : pending w n (v::xs) = w.toNat + 2^n * pending v 64 xs := by rw [pending_word]; rfl
  rw [h]
  constructor
  · have dvd : 2^d ∣ 2^64 := Nat.pow_dvd_pow _ le
    rw [BitVec.toNat_or,BitVec.toNat_shiftLeft,Nat.or_mod_two_pow,
      Nat.mod_mod_of_dvd _ dvd,← Nat.or_mod_two_pow,Nat.or_comm,← Nat.shiftLeft_add_eq_or_of_lt small,
      Nat.shiftLeft_eq,Nat.mul_comm v.toNat,Nat.add_comm _ w.toNat,Nat.add_mod,Nat.mul_mod,
      (pending_full v 64 d xs le).1,← Nat.mul_mod,← Nat.add_mod]
  rw [show 2^d = 2^n * 2^(d-n) by rw [← Nat.pow_add,Nat.add_sub_of_le (by omega)],
    ← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt small,Nat.zero_add,(pending_full v 64 (d-n) xs (by omega)).2]



theorem packedBase (b : w64) (lo : 2 ≤ b.toNat) (hi : b.toNat ≤ 62) (pow : b = b &&& -b) :
    ∃ d : Nat, 0 < d ∧ d ≤ 5 ∧ b.toNat = 2^d ∧ b = W64 (2^d) := by
  have classify : ∀ i : Fin 63, 2 ≤ i.val → W64 i.val = W64 i.val &&& -W64 i.val →
      i.val = 2 ∨ i.val = 4 ∨ i.val = 8 ∨ i.val = 16 ∨ i.val = 32 := by decide
  have be : W64 b.toNat = b := by word
  have h := classify ⟨b.toNat,by omega⟩ lo (by change W64 b.toNat = _; simpa only [be] using pow)
  change b.toNat = 2 ∨ b.toNat = 4 ∨ b.toNat = 8 ∨ b.toNat = 16 ∨ b.toNat = 32 at h
  rcases h with h|h|h|h|h
  · exact ⟨1,by decide,by decide,h,by rw [← be,h]; rfl⟩
  · exact ⟨2,by decide,by decide,h,by rw [← be,h]; rfl⟩
  · exact ⟨3,by decide,by decide,h,by rw [← be,h]; rfl⟩
  · exact ⟨4,by decide,by decide,h,by rw [← be,h]; rfl⟩
  · exact ⟨5,by decide,by decide,h,by rw [← be,h]; rfl⟩

theorem packedMask (w : w64) (d : Nat) (hi : d ≤ 5) :
    (w &&& ((W64 1 <<< W64 d) - W64 1)).toNat = w.toNat % 2^d := by
  have eq : ((W64 1 <<< W64 d) - W64 1).toNat = 2^d - 1 := by
    have h : ∀ i : Fin 6, ((W64 1 <<< W64 i.val) - W64 1).toNat = 2^i.val - 1 := by decide
    exact h ⟨d,by omega⟩
  rw [BitVec.toNat_and,eq,Nat.and_two_pow_sub_one_eq_mod]

theorem packedShift (w : w64) (n d : Nat) (le : d ≤ n) (small : w.toNat < 2^n) :
    (w >>> d).toNat < 2^(n-d) := by
  rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),
    ← Nat.pow_add,Nat.sub_add_cancel le]
  exact small

theorem pending_pos (w : w64) (n k : Nat) (ws : List w64)
    (norm : natNormalized ws) (lt : k < ws.length) : 0 < pending w n (ws.drop k) := by
  have pos := natValue_pos (ws.drop k) (by simp; omega) (by
    unfold natNormalized; rw [List.getLast?_drop,ite_eq_right (by omega)]; exact norm)
  exact Nat.add_pos_right _ (Nat.mul_pos (Nat.two_pow_pos _) (by omega))

end Perennial.math.big
