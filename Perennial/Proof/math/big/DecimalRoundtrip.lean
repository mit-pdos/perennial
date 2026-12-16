/- Canonical decimal output has neither an octal prefix nor digit separators. -/
module

public import Perennial.Proof.math.big.Parse

@[expose] public section

namespace Perennial.math.big

private theorem decimal_head (n : Nat) (pos : 0 < n) :
    (radixMagnitude 10 n).head? ≠ some (W8 48) := by
  rw [radixMagnitude]
  split
  · have h := decimal_head (n / 10) (by omega)
    obtain ⟨d, _, hd⟩ := radixMagnitude_head 10 (n / 10) (by decide) (by decide)
    rw [hd] at h
    simpa [List.head?_append, hd] using h
  have ok : ∀ i : Fin 10, 0 < i.val → radixDigit i.val ≠ W8 48 := by decide
  exact fun e => ok ⟨n, by omega⟩ pos (Option.some.inj e)
termination_by n
decreasing_by exact Nat.div_lt_self pos (by decide)

private theorem decimal_clean (n : Nat) : W8 95 ∉ radixMagnitude 10 n := by
  have ok : ∀ i : Fin 10, W8 95 ≠ radixDigit i.val := by decide
  rw [radixMagnitude]
  split
  · simp only [List.mem_append, List.mem_singleton, not_or]
    exact ⟨decimal_clean (n / 10), ok ⟨n % 10, by omega⟩⟩
  simpa using ok ⟨n, by omega⟩
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

private theorem read_clean (s : List w8) (h : W8 95 ∉ s) (a : DigitRun) :
    readDigits 10 true a s = readDigits 10 false a s := by
  induction s generalizing a with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.mem_cons, not_or] at h
    simp only [readDigits, Ne.symm h.1, false_and, ite_false, ih h.2]

private theorem decimal_magnitude (n : Nat) :
    parseMagnitude 0 (radixMagnitude 10 n) = parseMagnitude 10 (radixMagnitude 10 n) := by
  have hp : numberPrefix 0 (radixMagnitude 10 n) = {base := 10} := by
    by_cases z : n = 0
    · subst n; decide +kernel
    have h := decimal_head n (by omega)
    cases e : radixMagnitude 10 n with
    | nil => rfl
    | cons c cs =>
      have ne : c ≠ W8 48 := by intro eq; apply h; rw [e, eq]; rfl
      cases cs <;> simp only [numberPrefix, ne, ne_eq, not_true_eq_false, ite_false, not_false_eq_true, ite_true]
  unfold parseMagnitude
  rw [hp, show numberPrefix 10 (radixMagnitude 10 n) = {base := 10} by rfl]
  simp only [List.drop_zero, show (0 == (0:Nat)) = true by rfl, show ((10:Nat) == 0) = false by rfl, read_clean _ (decimal_clean n)]

theorem decimal_roundtrip (x : Int) :
    parseInt 0 (radixText 10 x) = some x ∧ (parseNumber 0 (radixText 10 x)).base = 10 ∧
      radixText 10 x ≠ go!"null" := by
  have mag := (decimal_magnitude x.natAbs).trans (parseMagnitude_radix 10 x.natAbs (by decide) (by decide))
  have nn : radixText 10 x ≠ go!"null" := by
    intro h
    have hp := parseInt_radixText 10 x (by decide) (by decide)
    rw [h, show parseInt 10 go!"null" = none by decide +kernel] at hp
    contradiction
  suffices parsed : (parseNumber 0 (radixText 10 x)).base = 10 ∧
      (parseNumber 0 (radixText 10 x)).valid = true ∧
      (parseNumber 0 (radixText 10 x)).used = (radixText 10 x).length ∧
      (parseNumber 0 (radixText 10 x)).value = x by
    exact ⟨by simp [parseInt, parsed.2.1, parsed.2.2.1, parsed.2.2.2], parsed.1, nn⟩
  rw [parseNumber, ite_eq_right (radixText_nonempty _ _), radixText]
  split
  · simp [signLength, mag]; omega
  obtain ⟨d, lt, hd⟩ := radixMagnitude_head 10 x.natAbs (by decide) (by decide)
  have good : ∀ i : Fin 10, radixDigit i.val ≠ W8 45 ∧ radixDigit i.val ≠ W8 43 := by decide
  obtain ⟨minus, plus⟩ := good ⟨d, lt⟩
  simp only [List.nil_append, signLength, hd, Option.some.injEq, minus, plus, false_or,
    ↓reduceIte, List.drop_zero, mag]; simp; omega

end Perennial.math.big
