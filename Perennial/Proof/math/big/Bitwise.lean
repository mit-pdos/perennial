/-
Relating word operations to Boolean operations on individual bits.
-/
module

public import Perennial.Proof.math.big.BitUpdate

@[expose] public section

namespace Perennial.math.big

def bitSet (x : Int) (i : Nat) : Bool := decide (bitAt x i = 1)

/-- The result is specified on every bit, including sign-extension bits. -/
def bitwise (op : Bool → Bool → Bool) (x y z : Int) : Prop :=
  ∀ i, bitSet z i = op (bitSet x i) (bitSet y i)

theorem bitSet_neg (x : Int) (hp : 0 < x) (i : Nat) :
    bitSet (-x) i = !bitSet (x - 1) i := by
  unfold bitSet
  rw [bitAt_neg x hp]
  unfold bitAt
  rw [Bool.eq_iff_iff, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
  omega

def wordAt (ws : List w64) (j : Nat) := ws[j]?.getD (W64 0)

theorem wordAt_eq (ws : List w64) (j : Nat) (hj : j < ws.length) :
    wordAt ws j = ws[j] := by simp [wordAt, List.getElem?_eq_getElem hj]

theorem wordAt_zero (ws : List w64) (j : Nat) (hj : ws.length ≤ j) :
    wordAt ws j = W64 0 := by simp [wordAt, List.getElem?_eq_none hj]

theorem bitSet_word (ws : List w64) (i : Nat) :
    bitSet (natValue ws) i = (wordAt ws (i / 64)).getLsbD (i % 64) := by
  have h := bitAt_word ws (i / 64) (i % 64) (by omega)
  rw [Nat.div_add_mod, bitAt_getLsbD] at h
  unfold bitSet wordAt
  rw [h]
  cases ((ws[i / 64]?).getD (W64 0)).getLsbD (i % 64) <;> rfl

theorem bitwise_of_words (op : Bool → Bool → Bool) (f : w64 → w64 → w64)
    (hf : ∀ a b k, k < 64 → (f a b).getLsbD k = op (a.getLsbD k) (b.getLsbD k))
    (xs ys zs : List w64)
    (hw : ∀ j, wordAt zs j = f (wordAt xs j) (wordAt ys j)) :
    bitwise op (natValue xs) (natValue ys) (natValue zs) := by
  intro i
  rw [bitSet_word, bitSet_word, bitSet_word, hw, hf _ _ _ (by omega)]

theorem wordAt_copy (zs xs : List w64) (n j : Nat) (hn : n ≤ zs.length) :
    wordAt (zs.take n ++ xs.drop n) j = if j < n then wordAt zs j else wordAt xs j := by
  have hl : (zs.take n).length = n := by rw [List.length_take, Nat.min_eq_left hn]
  unfold wordAt
  split
  · rename_i h
    rw [List.getElem?_append_left (by omega), List.getElem?_take, ite_eq_left h]
  rw [List.getElem?_append_right (by omega), hl, List.getElem?_drop, Nat.add_sub_of_le (by omega)]

end Perennial.math.big
