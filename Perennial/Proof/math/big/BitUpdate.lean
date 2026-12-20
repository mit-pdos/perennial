/-
Setting a single bit of a little-endian word slice.
-/
module

public import Perennial.Proof.math.big.Bit

@[expose] public section

namespace Perennial.math.big

/-- Only bit i changes. The quantifier also covers all the sign-extension bits. -/
def writesBit (x : Int) (i : Nat) (b y : Int) : Prop :=
  ∀ n, bitAt y n = if n = i then b else bitAt x n

theorem mask_bit (k : w64) (n : Nat) (hn : n < 64) :
    (W64 1 <<< k).getLsbD n = decide (n = k.toNat) := by
  rw [BitVec.getLsbD_shiftLeft', show W64 1 = 1#64 from rfl, BitVec.getLsbD_one]
  simp [hn]
  grind

theorem bitAt_getLsbD (w : w64) (n : Nat) :
    bitAt (uint.Z w) n = ((w.getLsbD n).toNat : Int) :=
  bitAt_nat w.toNat n

theorem word_clear_bit (w k : w64) (n : Nat) (hn : n < 64) :
    bitAt (uint.Z (w &&& ~~~(W64 1 <<< k))) n =
      if n = k.toNat then 0 else bitAt (uint.Z w) n := by
  rw [bitAt_getLsbD, bitAt_getLsbD, BitVec.getLsbD_and, BitVec.getLsbD_not, mask_bit _ _ hn]
  by_cases he : n = k.toNat <;> simp [he, hn]

theorem word_set_bit (w k : w64) (n : Nat) (hn : n < 64) :
    bitAt (uint.Z (w ||| (W64 1 <<< k))) n =
      if n = k.toNat then 1 else bitAt (uint.Z w) n := by
  rw [bitAt_getLsbD, bitAt_getLsbD, BitVec.getLsbD_or, mask_bit _ _ hn]
  by_cases he : n = k.toNat <;> simp [he]

theorem writesBit_store (ws : List w64) (i : Nat) (v : w64) (b : Int)
    (hi : i / 64 < ws.length)
    (hv : ∀ n, n < 64 → bitAt (uint.Z v) n =
      if n = i % 64 then b else bitAt (uint.Z ws[i / 64]) n) :
    writesBit (natValue ws) i b (natValue (ws.set (i / 64) v)) := by
  intro n
  have h := bitAt_word ws (n / 64) (n % 64) (by omega)
  have h' := bitAt_word (ws.set (i / 64) v) (n / 64) (n % 64) (by omega)
  rw [Nat.div_add_mod] at h h'
  rw [h, h']
  by_cases he : i / 64 = n / 64
  · rw [← he, List.getElem?_set_self hi, List.getElem?_eq_getElem hi,
      Option.getD_some, Option.getD_some, hv _ (by omega)]
    split <;> split <;> first | rfl | omega
  rw [List.getElem?_set_ne he, ite_eq_right (by omega)]

theorem clear_above (ws : List w64) (i : Nat) (hi : ws.length ≤ i / 64) :
    writesBit (natValue ws) i 0 (natValue ws) := by
  intro n
  split
  · subst n
    have h := bitAt_word ws (i / 64) (i % 64) (by omega)
    rw [Nat.div_add_mod, List.getElem?_eq_none hi] at h
    rw [h]
    simp [bitAt, uint.Z]
  rfl

theorem natValue_pad (ws : List w64) (n : Nat) :
    natValue (ws ++ List.replicate n (W64 0)) = natValue ws := by
  induction ws with
  | nil =>
    rw [List.nil_append]
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ, natValue, natValue, ih]; rfl
  | cons w ws ih => rw [List.cons_append, natValue, ih]; rfl

/-- The updated word is nonzero. It either becomes the high word or
leaves the old nonzero high word unchanged. -/
theorem normalized_set_bit (ws : List w64) (j : Nat) (k : w64) (hk : k.toNat < 64)
    (hj : j < ws.length) (hn : natNormalized ws ∨ ws.length = j + 1) :
    natNormalized (ws.set j (ws[j] ||| (W64 1 <<< k))) := by
  unfold natNormalized at *
  rw [List.getLast?_eq_getElem?, List.length_set]
  by_cases he : j = ws.length - 1
  · rw [← he, List.getElem?_set_self hj]
    intro h
    have hz := congrArg (fun w : w64 => w.getLsbD k.toNat) (Option.some.inj h)
    simp only [BitVec.getLsbD_or, mask_bit _ _ hk, decide_true, Bool.or_true] at hz
    simp at hz
  rw [List.getElem?_set_ne he, ← List.getLast?_eq_getElem?]
  exact hn.resolve_right (by omega)

end Perennial.math.big
