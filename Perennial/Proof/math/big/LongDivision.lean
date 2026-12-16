/-
The quotient suffix and the residual dividend in long division.
-/
module

public import Perennial.Proof.math.big.Quotient
public import Perennial.Proof.math.big.Compare

@[expose] public section

namespace Perennial.math.big

/-- The divisor is shifted so that the highest bit is set. -/
def scaledDivisor (vs : List w64) : Prop :=
  2 ≤ vs.length ∧ 2^63 ≤ uint.Z (wordAt vs (vs.length - 1))

theorem scaledDivisor.normal {vs : List w64} (hv : scaledDivisor vs) : natNormalized vs := by
  obtain ⟨hn, ha⟩ := hv
  have h : vs ≠ [] := by intro he; simp [he] at hn
  rw [wordAt_eq _ _ (by omega)] at ha
  rw [natNormalized, List.getLast?_eq_some_getLast h, List.getLast_eq_getElem]
  intro he
  rw [Option.some.inj he] at ha
  contradiction

/-- k counts the unprocessed digits. h is the saved high word for
the next step, including the synthetic leading zero at the start. -/
structure DivisionState (us vs qs rs : List w64) (k : Nat) (h : w64) : Prop where
  eqn : natValue us = natValue rs + radix k * natValue (qs.drop k) * natValue vs
  small : natValue (rs.drop k) < natValue vs
  high : natValue (rs.drop (k + vs.length - 1)) = uint.Z h

theorem division_start (us vs qs : List w64) (hv : scaledDivisor vs)
    (hz : natValue (qs.drop (us.length + 1 - vs.length)) = 0) :
    DivisionState us vs qs us (us.length + 1 - vs.length) (W64 0) := by
  have := hv.1
  refine ⟨by rw [hz]; simp, natValue_lt_of_length_lt _ _ hv.normal (by rw [List.length_drop]; omega), ?_⟩
  rw [List.drop_eq_nil_of_le (by omega)]
  rfl

theorem DivisionState.window {us vs qs rs : List w64} {j : Nat} {h : w64}
    (st : DivisionState us vs qs rs (j+1) h) (hv : scaledDivisor vs) :
    TrialWindow (natValue (rs.drop j)) (natValue vs) h (wordAt rs (j+vs.length-1))
      (wordAt rs (j+vs.length-2)) (wordAt vs (vs.length-1)) (wordAt vs (vs.length-2)) (vs.length-2) := by
  have := hv.1
  have he := st.high
  rw [show j+1+vs.length-1 = j+vs.length by omega] at he
  have ha := hv.2
  rw [show vs.length-1 = vs.length-2+1 by omega] at ha
  have hw := trial_window rs vs j (vs.length-2) h (by omega) ha he st.small
  rw [show j+(vs.length-2) = j+vs.length-2 by omega, show j+vs.length-2+1 = j+vs.length-1 by omega,
    show vs.length-2+1 = vs.length-1 by omega] at hw
  exact hw


theorem DivisionState.above {us vs qs rs : List w64} {j : Nat} {h : w64}
    (st : DivisionState us vs qs rs (j+1) h) :
    natValue (rs.drop (j+vs.length+1)) = 0 := by
  have he := st.high
  rw [show j+1+vs.length-1 = j+vs.length by omega, suffix_digit] at he
  have := natValue_nonneg (rs.drop (j+vs.length+1))
  have : 0 ≤ uint.Z (wordAt rs (j+vs.length)) := by word
  have : uint.Z h < 2^64 := by word
  omega

theorem DivisionState.section_value {us vs qs rs : List w64} {j w : Nat} {h : w64}
    (st : DivisionState us vs qs rs (j+1) h)
    (hw : w = vs.length + 1 ∨ j+w = rs.length) :
    natValue (rs.drop (j+w)) = 0 ∧ natValue (subslice j (j+w) rs) = natValue (rs.drop j) := by
  have ht : natValue (rs.drop (j+w)) = 0 := by
    rcases hw with rfl | he
    · rw [← Nat.add_assoc]; exact st.above
    rw [he, List.drop_length]; rfl
  have he := natValue_append ((rs.drop j).take w) ((rs.drop j).drop w)
  rw [List.take_append_drop, List.drop_drop, ht, Int.mul_zero, Int.add_zero] at he
  rw [subslice, List.drop_take, Nat.add_sub_cancel_left]
  exact ⟨ht, he.symm⟩

/-- The digit can be omitted if the caller supplied a short output buffer.
The quotient bound forces that digit to be zero. -/
theorem DivisionState.advance {us vs qs rs : List w64} {j w : Nat} {h : w64}
    (st : DivisionState us vs qs rs (j+1) h)
    (hv : scaledDivisor vs) (hj : j ≤ rs.length) (hj' : j ≤ qs.length)
    (hfit : natValue us < radix qs.length * natValue vs)
    (hw : w = vs.length + 1 ∨ j+w = rs.length)
    (out : List w64) (q : w64)
    (he : natValue (rs.drop j) = uint.Z q * natValue vs + natValue out)
    (hr : natValue out < natValue vs) :
    let next := rs.take j ++ out ++ rs.drop (j+w)
    (j = qs.length → q = W64 0) ∧
    DivisionState us vs (qs.set j q) next j (wordAt next (j+vs.length-1)) := by
  let next := rs.take j ++ out ++ rs.drop (j+w)
  have hl : (rs.take j).length = j := by rw [List.length_take, Nat.min_eq_left hj]
  have hv' := natValue_nonneg vs
  have ht := (st.section_value hw).1
  have hn : natValue (next.drop j) = natValue out := by
    unfold next
    rw [List.append_assoc, List.drop_left' hl, natValue_append, ht, Int.mul_zero, Int.add_zero]
  have heq : natValue rs = natValue next + radix j * uint.Z q * natValue vs := by
    have hs := natValue_append (rs.take j) (rs.drop j)
    rw [List.take_append_drop, hl, he] at hs
    unfold next
    rw [natValue_append, ht, Int.mul_zero, Int.add_zero, natValue_append, hl]
    grind
  have hp := st.eqn
  rw [heq, radix_succ] at hp
  have hzero : j = qs.length → q = W64 0 := by
    intro hjq
    rw [← hjq] at hfit
    rw [List.drop_eq_nil_of_le (by omega), natValue, Int.mul_zero, Int.zero_mul, Int.add_zero] at hp
    by_cases hq : q = W64 0
    · exact hq
    have hge := Int.mul_le_mul_of_nonneg_left (show 1 ≤ uint.Z q by word) (Int.le_of_lt (radix_pos j))
    rw [Int.mul_one] at hge
    have := Int.mul_le_mul_of_nonneg_right hge hv'
    have := natValue_nonneg next
    omega
  refine ⟨hzero, ?_, by rw [hn]; exact hr, ?_⟩
  · have hd : natValue ((qs.set j q).drop j) =
        uint.Z q + 2^64 * natValue (qs.drop (j+1)) := by
      rw [suffix_digit, List.drop_set_of_lt (by omega)]
      by_cases hb : j < qs.length
      · rw [wordAt_eq _ _ (by simp [hb]), List.getElem_set_self]
      rw [wordAt_zero _ _ (by simp; omega), hzero (by omega)]
    rw [hd]
    grind
  · have hs := (suffix_bounds next j vs.length).1
    have hb := natValue_lt_radix vs
    rw [hn] at hs
    have hz : natValue (next.drop (j+vs.length)) = 0 := by
      have := natValue_nonneg (next.drop (j+vs.length))
      apply Classical.byContradiction
      intro hne
      have hge := Int.mul_le_mul_of_nonneg_left
        (show 1 ≤ natValue (next.drop (j+vs.length)) by omega) (Int.le_of_lt (radix_pos vs.length))
      omega
    change natValue (next.drop _) = _
    rw [suffix_digit, show j+vs.length-1+1 = j+vs.length by have := hv.1; omega, hz,
      Int.mul_zero, Int.add_zero]

end Perennial.math.big
