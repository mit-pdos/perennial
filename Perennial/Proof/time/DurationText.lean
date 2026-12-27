/-
The text of a duration (`Duration.String`): `time.durationText` of `u` nanoseconds and `time.durationString` of any duration, and the pure facts that the
proofs of `fmtInt`, `fmtFrac` and `Duration.format` need: a text is written from its end, digit by digit; what the digits are read back as; the lengths.
-/
module

public import Perennial.Proof.time.Base
public import Perennial.Proof.time.ParseDurationBasics
public import Perennial.Proof.internal.strconv.FormatBasics

@[expose] public section

noncomputable section

namespace Perennial

/-- The decimal form of `n` (`time.fmtInt`). -/
def time.natText (n : Nat) : GoString := internal.strconv.fmtUint (W64 n) (W64 10)

/-- The `p` low decimal digits of `v` in front of `acc`, zeros at the end dropped (`time.fmtFrac`'s loop). -/
def time.fracDigits : Nat → Nat → GoString → GoString
  | _, 0, acc => acc
  | v, p + 1, acc =>
    time.fracDigits (v / 10) p (if acc = [] ∧ v % 10 = 0 then [] else W8 (48 + (v % 10 : Nat)) :: acc)

/-- The fraction `v % 10^p / 10^p`: `.` and its digits, or nothing when it is zero (`time.fmtFrac`). -/
def time.fracText (v p : Nat) : GoString :=
  if time.fracDigits v p [] = [] then [] else W8 46 :: time.fracDigits v p []

/-- The text `d.String()` of a duration of `u` nanoseconds: `0s`, `15ns`, `1.5µs`, `2ms`, `1.5s`, `1h0m10s`. -/
def time.durationText (u : Nat) : GoString :=
  if u = 0 then go!"0s"
  else if u < 1000 then time.natText u ++ go!"ns"
  else if u < 1000000 then time.natText (u / 1000) ++ (time.fracText u 3 ++ [W8 194, W8 181, W8 115])
  else if u < 1000000000 then time.natText (u / 1000000) ++ (time.fracText u 6 ++ go!"ms")
  else
    let s := u / 1000000000
    let secs := time.natText (s % 60) ++ (time.fracText u 9 ++ go!"s")
    if s < 60 then secs
    else if s < 3600 then time.natText (s / 60) ++ (go!"m" ++ secs)
    else time.natText (s / 3600) ++ (go!"h" ++ (time.natText (s / 60 % 60) ++ (go!"m" ++ secs)))

/-- The text `d.String()` of any duration of `z` nanoseconds: `time.durationText` of its size, after a `-` when it is negative. -/
def time.durationString (z : Int) : GoString :=
  if z < 0 then W8 45 :: time.durationText z.natAbs else time.durationText z.natAbs

/-- The text of a duration that is not negative. -/
theorem time.durationString_nonneg {z : Int} (h : 0 ≤ z) : time.durationString z = time.durationText z.toNat := by
  unfold time.durationString
  rw [ite_eq_right (by omega), show z.natAbs = z.toNat by omega]

namespace time
open internal.strconv

theorem digitsNat_cons (c : w8) (t : GoString) :
    digitsNat (c :: t) = (c.toNat - 48) * 10 ^ t.length + digitsNat t := by
  have key : ∀ (t : GoString) (a : Nat), t.foldl (fun a c => a * 10 + (c.toNat - 48)) a =
      a * 10 ^ t.length + t.foldl (fun a c => a * 10 + (c.toNat - 48)) 0 := by
    intro t
    induction t with
    | nil => simp
    | cons c t ih =>
      intro a
      simp only [List.foldl_cons, List.length_cons]
      rw [ih, ih (0 * 10 + _), Nat.pow_succ, Nat.add_mul, Nat.zero_mul, Nat.zero_add, Nat.mul_assoc,
        Nat.mul_comm 10, Nat.add_assoc]
  show (c :: t).foldl _ 0 = _
  rw [List.foldl_cons, key]
  simp [digitsNat]

theorem digitChar10 {g : Nat} (h : g < 10) : (digitChar g).toNat = 48 + g := by
  have : ∀ g : Fin 10, (digitChar g.val).toNat = 48 + g.val := by decide +kernel
  exact this ⟨g, h⟩

theorem W8_digit {g : Nat} (h : g < 10) : (W8 (48 + (g : Nat) : Int)).toNat = 48 + g := by
  have : ∀ g : Fin 10, (W8 (48 + (g.val : Nat) : Int)).toNat = 48 + g.val := by decide +kernel
  exact this ⟨g, h⟩

theorem natText_facts (n : Nat) (h : n < 2 ^ 64) :
    (∀ c ∈ natText n, isDecDigit c = true) ∧ digitsNat (natText n) = n ∧ natText n ≠ [] := by
  have hn : (W64 (n : Int)).toNat = n := by
    have : uint.nat (W64 (n : Int)) = n := by word
    exact this
  unfold natText fmtUint
  rw [dite_eq_left (by decide), hn]
  have hlt := baseDigits_lt (W64 10).toNat (by decide) n
  have hv := digitsVal_baseDigits (W64 10).toNat (by decide) n
  have hne := baseDigits_ne_nil (W64 10).toNat (by decide) n
  generalize baseDigits (W64 10).toNat _ n = ds at hlt hv hne ⊢
  have h10 : (W64 10).toNat = 10 := rfl
  rw [h10] at hlt hv
  refine ⟨?_, ?_, by simpa using hne⟩
  · intro c hc
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hc
    rw [isDecDigit_iff, digitChar10 (hlt g hg)]
    have := hlt g hg
    omega
  · rw [← hv]
    clear hv hne h
    induction ds using list_snoc_induction with
    | nil => rfl
    | append_singleton l a ih =>
      rw [List.map_append, List.map_singleton, digitsNat_snoc,
        ih (fun d hd => hlt d (List.mem_append_left _ hd)), digitsVal_append,
        digitChar10 (hlt a (by simp))]
      omega

theorem fracDigits_facts (p : Nat) : ∀ (v q V : Nat) (acc : GoString),
    (∀ c ∈ acc, isDecDigit c = true) → acc.length ≤ q → digitsNat acc * 10 ^ (q - acc.length) = V →
    (∀ c ∈ fracDigits v p acc, isDecDigit c = true) ∧ (fracDigits v p acc).length ≤ p + q ∧
      digitsNat (fracDigits v p acc) * 10 ^ (p + q - (fracDigits v p acc).length) =
        v % 10 ^ p * 10 ^ q + V := by
  induction p with
  | zero =>
    intro v q V acc h1 h2 h3
    simp only [fracDigits, Nat.zero_add, Nat.pow_zero, Nat.mod_one, Nat.zero_mul]
    exact ⟨h1, h2, h3⟩
  | succ p ih =>
    intro v q V acc h1 h2 h3
    have hg : v % 10 < 10 := Nat.mod_lt _ (by decide)
    have key := ih (v / 10) (q + 1) (v % 10 * 10 ^ q + V)
      (if acc = [] ∧ v % 10 = 0 then [] else W8 (48 + (v % 10 : Nat)) :: acc) (by
        split
        · simp
        · intro c hc
          rcases List.mem_cons.1 hc with rfl | hc
          · rw [isDecDigit_iff, W8_digit hg]; omega
          · exact h1 c hc) (by split <;> simp <;> omega) (by
        split
        · rename_i h
          obtain ⟨rfl, h⟩ := h
          simp only [digitsNat_nil, Nat.zero_mul] at h3 ⊢
          rw [h, ← h3, Nat.zero_mul]
        · rw [digitsNat_cons, W8_digit hg, List.length_cons, Nat.add_sub_add_right, Nat.add_mul,
            Nat.add_sub_cancel_left, h3, Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_cancel' h2])
    rw [fracDigits]
    rw [show p + 1 + q = p + (q + 1) by omega]
    refine ⟨key.1, key.2.1, key.2.2.trans ?_⟩
    have hm : v % 10 ^ (p + 1) = v / 10 % 10 ^ p * 10 + v % 10 := by
      rw [Nat.pow_succ, Nat.mul_comm, Nat.mod_mul]; omega
    rw [hm, Nat.add_mul, Nat.pow_succ, Nat.mul_comm (10 ^ q) 10, ← Nat.mul_assoc, Nat.add_assoc]

theorem fracText_length (v p : Nat) : (fracText v p).length ≤ p + 1 := by
  have := (fracDigits_facts p v 0 0 [] (by simp) (Nat.le_refl _) rfl).2.1
  unfold fracText
  split
  · simp
  · simp only [List.length_cons]; omega

theorem digitChar_lt10 {g : Nat} (h : g < 10) : digitChar g = W8 (48 + (g : Nat) : Int) := by
  unfold digitChar; rw [ite_eq_left h]

theorem natText_eq (n : Nat) (h : n < 2 ^ 64) : natText n = (baseDigits 10 (by decide) n).map digitChar := by
  have hn : (W64 (n : Int)).toNat = n := by
    have : uint.nat (W64 (n : Int)) = n := by word
    exact this
  unfold natText fmtUint
  rw [dite_eq_left (by decide), hn]
  rfl

theorem natText_lt10 {n : Nat} (h : n < 10) : natText n = [W8 (48 + (n : Nat) : Int)] := by
  rw [natText_eq n (by omega), baseDigits, ite_eq_left h, List.map_singleton, digitChar_lt10 h]

theorem natText_step {n : Nat} (h : 10 ≤ n) (hn : n < 2 ^ 64) :
    natText n = natText (n / 10) ++ [W8 (48 + (n % 10 : Nat) : Int)] := by
  rw [natText_eq n hn, natText_eq (n / 10) (by omega), baseDigits, ite_eq_right (by omega), List.map_append, List.map_singleton,
    digitChar_lt10 (Nat.mod_lt _ (by decide))]

/-- The digits of `n`, none for 0 (what `fmtInt`'s loop has left to write). -/
def digitsOf (n : Nat) : GoString := if n = 0 then [] else natText n

theorem digitsOf_step {n : Nat} (h : 0 < n) (hn : n < 2 ^ 64) :
    digitsOf n = digitsOf (n / 10) ++ [W8 (48 + (n % 10 : Nat) : Int)] := by
  unfold digitsOf
  rw [ite_eq_right (by omega)]
  by_cases h10 : n < 10
  · rw [ite_eq_left (by omega), natText_lt10 h10, Nat.mod_eq_of_lt h10]; rfl
  · rw [ite_eq_right (by omega), natText_step (by omega) hn]

theorem natText_length_le {n k : Nat} (hn : n < 2 ^ 64) (h : n < 10 ^ (k + 1)) : (natText n).length ≤ k + 1 := by
  rw [natText_eq n hn, List.length_map]
  exact baseDigits_length_le_pow _ _ k n h

theorem durationText_length_le {u : Nat} (hu : u ≤ 2 ^ 63) : (durationText u).length ≤ 24 := by
  have f3 := fracText_length u 3
  have f6 := fracText_length u 6
  have f9 := fracText_length u 9
  unfold durationText
  dsimp only
  repeat' split
  · decide
  · have := natText_length_le (n := u) (k := 2) (by omega) (by omega)
    simp only [List.length_append, List.length_cons, List.length_nil]; omega
  · have := natText_length_le (n := u / 1000) (k := 2) (by omega) (by omega)
    simp only [List.length_append, List.length_cons, List.length_nil]; omega
  · have := natText_length_le (n := u / 1000000) (k := 2) (by omega) (by omega)
    simp only [List.length_append, List.length_cons, List.length_nil]; omega
  all_goals
    have h1 := natText_length_le (n := u / 1000000000 % 60) (k := 1) (by omega) (by omega)
    have h2 := natText_length_le (n := u / 1000000000 / 60 % 60) (k := 1) (by omega) (by omega)
  · simp only [List.length_append, List.length_cons, List.length_nil]; omega
  · have := natText_length_le (n := u / 1000000000 / 60) (k := 1) (by omega) (by omega)
    simp only [List.length_append, List.length_cons, List.length_nil]; omega
  · have := natText_length_le (n := u / 1000000000 / 3600) (k := 6) (by omega) (by omega)
    simp only [List.length_append, List.length_cons, List.length_nil]; omega

/-- `buf` with a byte written before its tail. -/
theorem drop_set_pred {ys : List w8} {i : Nat} (c : w8) (h : i < ys.length) : (ys.set i c).drop i = c :: ys.drop (i + 1) := by
  rw [List.drop_eq_getElem_cons (by simpa using h), List.getElem_set_self, List.drop_set_of_lt (by omega)]

end time

end Perennial
