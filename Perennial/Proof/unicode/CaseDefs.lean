/-
What `unicode.ToLower` returns, and lemmas about it.
-/
module

public import Perennial.Proof.unicode.Base

@[expose] public section

noncomputable section

namespace Perennial

namespace unicode

/-- `To(c, r)` for a case `c` (`UpperCase`, `LowerCase` or `TitleCase`): `r` mapped by the range of Go's table
`CaseRanges` that contains it, and `r` itself if none does. -/
def toCase (c : w64) (r : w32) : w32 :=
  match caseRangesTab.find? (inCaseRange r) with
  | some t => convertCaseOf c r t
  | none => r

/-- `ToLower(r)`: `r` in lower case, as Go's table `CaseRanges` gives it (its simple mapping: one rune to one rune). -/
def toLower (r : w32) : w32 :=
  if sint.Z r ≤ 127 then (if 65 ≤ sint.Z r ∧ sint.Z r ≤ 90 then r + W32 32 else r) else toCase (W64 1) r

/-- What `toLower_nonneg` needs of an entry of the table. -/
def lowerOk (t : CaseRangeT) : Bool :=
  decide (0 ≤ sint.Z t.1 ∧ sint.Z t.2.1 ≤ 1114111 ∧
    (sint.Z t.2.2.2.1 ≤ 1114111 → 0 ≤ sint.Z t.1 + sint.Z t.2.2.2.1))

theorem caseRangesTab_lowerOk : caseRangesTab.all lowerOk = true := by decide +kernel

/-- The lower case of a code point is not negative. -/
theorem toLower_nonneg (r : w32) (h : 0 ≤ sint.Z r) : 0 ≤ sint.Z (toLower r) := by
  unfold toLower
  split
  · split <;> word
  unfold toCase
  split
  · rename_i t ht
    have hin : sint.Z t.1 ≤ sint.Z r ∧ sint.Z r ≤ sint.Z t.2.1 := by
      have := List.find?_some ht
      simpa [inCaseRange] using this
    have hok : 0 ≤ sint.Z t.1 ∧ sint.Z t.2.1 ≤ 1114111 ∧
        (sint.Z t.2.2.2.1 ≤ 1114111 → 0 ≤ sint.Z t.1 + sint.Z t.2.2.2.1) :=
      of_decide_eq_true (List.all_eq_true.1 caseRangesTab_lowerOk t (List.mem_of_find?_eq_some ht))
    have hd : t.delta (W64 1) = t.2.2.2.1 := rfl
    unfold convertCaseOf
    rw [hd]
    split
    · have hle : ((r - t.1) &&& ~~~(W32 1) ||| W32 (sint.Z (W64 1 &&& W64 1))).toNat < 2 ^ 21 := by
        rw [BitVec.toNat_or]
        refine Nat.or_lt_two_pow ?_ (by decide)
        rw [BitVec.toNat_and]
        exact Nat.lt_of_le_of_lt Nat.and_le_left (by word)
      generalize ((r - t.1) &&& ~~~(W32 1) ||| W32 (sint.Z (W64 1 &&& W64 1))) = x at hle ⊢
      word
    · have := hok.2.2 (by omega)
      word
  · exact h

end unicode

end Perennial
