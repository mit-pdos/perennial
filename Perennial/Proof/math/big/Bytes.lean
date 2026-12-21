/-
Unsigned big-endian values of byte strings.
-/
module

public import Perennial.Proof.math.big.Base

@[expose] public section

namespace Perennial.math.big

def byteValue (bs : List w8) : Int :=
  bs.foldl (fun n b => 256 * n + uint.Z b) 0

theorem byteValue_snoc (bs : List w8) (b : w8) :
    byteValue (bs ++ [b]) = 256 * byteValue bs + uint.Z b := by
  simp [byteValue, List.foldl_append]

theorem byteValue_append (xs ys : List w8) :
    byteValue (xs ++ ys) = 256 ^ ys.length * byteValue xs + byteValue ys := by
  obtain ⟨l, rfl⟩ : ∃ l : List w8, ys = l.reverse := ⟨ys.reverse, by simp⟩
  induction l with
  | nil => simp [byteValue]
  | cons b ys ih =>
    rw [List.reverse_cons]
    rw [← List.append_assoc, byteValue_snoc, ih, byteValue_snoc, List.length_append,
      List.length_singleton, Int.pow_succ]
    grind

theorem byteValue_word (w : w64) : byteValue (u64Le w).reverse = uint.Z w := by
  rw [encoding.binary.u64Le_8]
  simp only [byteValue, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    List.foldl_cons, List.foldl_nil]
  word

theorem byteValue_decode (bs : List w8) (hl : bs.length = 8) :
    uint.Z (leToU64 bs.reverse) = byteValue bs := by
  rw [← byteValue_word, leToU64_le _ (by simpa), List.reverse_reverse]

end Perennial.math.big
