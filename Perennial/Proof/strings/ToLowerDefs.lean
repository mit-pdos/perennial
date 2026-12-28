/-
What `strings.ToLower` returns for an ASCII string.
-/
module

public import Perennial.Proof.strings.MapDefs
public import Perennial.Proof.unicode.CaseDefs

@[expose] public section

noncomputable section

namespace Perennial

namespace strings

/-- An ASCII byte in lower case: a letter `A` to `Z` plus 32. -/
def asciiLower (c : w8) : w8 := if 65 ≤ c.toNat ∧ c.toNat ≤ 90 then c + 32 else c

/-- **`strings.ToLower` of an ASCII string**: `s` with each letter `A` to `Z` in lower case. -/
theorem toLower_ascii (s : GoString) (h : ∀ c ∈ s, c.toNat < 128) : mapRunes unicode.toLower s = s.map asciiLower := by
  refine mapRunes_ascii _ _ (fun c hc => ?_) s h
  have hz : sint.Z (W32 (uint.Z c)) = c.toNat := by word
  unfold unicode.toLower asciiLower
  rw [hz, ite_eq_left (by omega)]
  by_cases h1 : 65 ≤ c.toNat ∧ c.toNat ≤ 90
  · rw [ite_eq_left (by omega), ite_eq_left h1]
    constructor <;> word
  · rw [ite_eq_right (by omega), ite_eq_right h1]
    exact ⟨rfl, hc⟩

end strings

end Perennial
