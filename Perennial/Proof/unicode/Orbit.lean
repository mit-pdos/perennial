/-
The orbits of `SimpleFold` (`simpleFoldOf`): runes equivalent under Unicode simple case folding,
and the facts about Go's tables that `strings.EqualFold`'s search of an orbit relies on (each
orbit is a cycle that visits its runes in increasing order, from any of them, before wrapping
around), checked on every rune the tables name.
-/
module

public import Perennial.Proof.unicode.Base

@[expose] public section

namespace Perennial

namespace unicode

/-- `SimpleFold` applied `k` times. -/
def foldIter : Nat → w32 → w32
  | 0, r => r
  | k + 1, r => foldIter k (simpleFoldOf r)

/-- `a` and `b` are equivalent under Unicode simple case folding: `b` is in the orbit of `a`
under `SimpleFold`. -/
def foldEquiv (a b : w32) : Prop := ∃ k, foldIter k a = b

/-- The length of `r`'s orbit (at most 4 in Go's tables; `0` if longer). -/
def cycleLen (r : w32) : Nat :=
  if foldIter 1 r = r then 1 else if foldIter 2 r = r then 2 else if foldIter 3 r = r then 3
  else if foldIter 4 r = r then 4 else 0

/-- `r`'s orbit is a cycle in which every rune above `r` is reached through runes between `r`
and it: what makes `EqualFold`'s search (`SimpleFold` from `r` until `r` or a rune at least the
target) find every target in the orbit. -/
def orbitOK (r : w32) : Bool :=
  decide (cycleLen r ≠ 0) && (List.range (cycleLen r)).all fun m => (List.range m).all fun j =>
    decide (j = 0 ∨ ¬ sint.Z r < sint.Z (foldIter m r) ∨
      (foldIter j r ≠ r ∧ sint.Z (foldIter j r) < sint.Z (foldIter m r)))

/-! The tables, rune by rune: the runes `SimpleFold` does not fix are the ASCII ones, the
`From`s of `caseOrbit`, and the runes of the ranges of `CaseRanges`. -/

theorem orbitOK_ascii : ((List.range 128).all fun n => orbitOK (W32 n)) = true := by
  decide +kernel

theorem orbitOK_caseOrbit : (caseOrbitTab.all fun p => orbitOK (W32 (uint.Z p.1))) = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem orbitOK_caseRanges : (caseRangesTab.all fun t =>
    (List.range' (sint.Z t.1).toNat ((sint.Z t.2.1 - sint.Z t.1).toNat + 1)).all
      fun n => orbitOK (W32 n)) = true := by
  decide +kernel

theorem foldIter_add (a b : Nat) (r : w32) : foldIter (a + b) r = foldIter a (foldIter b r) := by
  induction b generalizing r with
  | zero => rfl
  | succ b ih =>
    show foldIter (a + b + 1) r = foldIter a (foldIter b (simpleFoldOf r))
    simp only [foldIter, ih]

theorem orbitOK_all (r : w32) : orbitOK r = true := by
  by_cases hfix : simpleFoldOf r = r
  · have h1 : foldIter 1 r = r := hfix
    simp [orbitOK, cycleLen, h1]
  · unfold simpleFoldOf at hfix
    split at hfix
    · exact absurd rfl hfix
    split at hfix
    · rename_i h1 h2
      have h := List.all_eq_true.1 orbitOK_ascii (sint.nat r) (List.mem_range.2 (by word))
      rwa [show W32 (sint.nat r : Int) = r by word] at h
    split at hfix
    · rename_i p hp
      have hp1 := List.find?_some hp
      simp only [decide_eq_true_eq] at hp1
      have hmem := List.mem_of_find?_eq_some hp
      have h := List.all_eq_true.1 orbitOK_caseOrbit p hmem
      rwa [hp1, show W32 (sint.Z r) = r by word] at h
    split at hfix
    · rename_i h1 h2 _ t ht
      have hmem := List.mem_of_find?_eq_some ht
      have hin := List.find?_some ht
      simp only [inCaseRange, decide_eq_true_eq] at hin
      have h := List.all_eq_true.1 orbitOK_caseRanges t hmem
      have h' := List.all_eq_true.1 h (sint.Z r).toNat (List.mem_range'_1.2 (by omega))
      rwa [show W32 ((sint.Z r).toNat : Int) = r by
        rw [Int.toNat_of_nonneg (by omega)]; word] at h'
    · exact absurd rfl hfix

/-- The orbit of every rune is a cycle (of length at most 4). -/
theorem cycleLen_pos (r : w32) : 0 < cycleLen r := by
  have h := orbitOK_all r
  simp only [orbitOK, Bool.and_eq_true, decide_eq_true_eq] at h
  omega

theorem foldIter_cycleLen (r : w32) : foldIter (cycleLen r) r = r := by
  have h := cycleLen_pos r
  unfold cycleLen at h ⊢
  by_cases h1 : foldIter 1 r = r
  · simp only [h1, ↓reduceIte]
  by_cases h2 : foldIter 2 r = r
  · simp only [h1, h2, ↓reduceIte]
  by_cases h3 : foldIter 3 r = r
  · simp only [h1, h2, h3, ↓reduceIte]
  by_cases h4 : foldIter 4 r = r
  · simp only [h1, h2, h3, h4, ↓reduceIte]
  simp only [h1, h2, h3, h4, ↓reduceIte] at h
  omega

theorem foldIter_mul_cycleLen (q : Nat) (r : w32) : foldIter (cycleLen r * q) r = r := by
  induction q with
  | zero => rfl
  | succ q ih => rw [Nat.mul_succ, Nat.add_comm, foldIter_add, ih, foldIter_cycleLen]

theorem foldIter_mod (k : Nat) (r : w32) : foldIter k r = foldIter (k % cycleLen r) r := by
  conv => lhs; rw [← Nat.mod_add_div k (cycleLen r)]
  rw [foldIter_add, foldIter_mul_cycleLen]

theorem foldEquiv_iff_lt (a b : w32) :
    foldEquiv a b ↔ ∃ m < cycleLen a, foldIter m a = b := by
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k % cycleLen a, Nat.mod_lt _ (cycleLen_pos a), (foldIter_mod k a).symm⟩
  · rintro ⟨m, -, h⟩; exact ⟨m, h⟩

theorem foldEquiv_refl (a : w32) : foldEquiv a a := ⟨0, rfl⟩

theorem foldEquiv_symm {a b : w32} (h : foldEquiv a b) : foldEquiv b a := by
  obtain ⟨m, rfl⟩ := h
  refine ⟨cycleLen a * (m + 1) - m, ?_⟩
  rw [← foldIter_add, Nat.sub_add_cancel (by
    have := cycleLen_pos a
    calc m ≤ m + 1 := Nat.le_succ m
      _ = 1 * (m + 1) := (Nat.one_mul _).symm
      _ ≤ cycleLen a * (m + 1) := Nat.mul_le_mul_right _ this), foldIter_mul_cycleLen]

/-- `EqualFold`'s search of `lo`'s orbit for `hi` (above `lo`): `SimpleFold` from `lo` while the
rune is neither `lo` nor at least `hi`. Where it stops, after `k` steps, it has found `hi` exactly
when `hi` is in the orbit. -/
theorem foldIter_search (lo hi : w32) (hlt : sint.Z lo < sint.Z hi) (k : Nat) (hk : 1 ≤ k)
    (hpre : ∀ j, 1 ≤ j → j < k → foldIter j lo ≠ lo ∧ sint.Z (foldIter j lo) < sint.Z hi)
    (hexit : foldIter k lo = lo ∨ sint.Z hi ≤ sint.Z (foldIter k lo)) :
    foldIter k lo = hi ↔ foldEquiv lo hi := by
  constructor
  · intro h; exact ⟨k, h⟩
  · intro h
    obtain ⟨m, hm, rfl⟩ := (foldEquiv_iff_lt lo hi).1 h
    have hok := orbitOK_all lo
    simp only [orbitOK, Bool.and_eq_true, List.all_eq_true, List.mem_range,
      decide_eq_true_eq] at hok
    have hm0 : m ≠ 0 := by rintro rfl; simp only [foldIter] at hlt; omega
    rcases Nat.lt_trichotomy k m with hkm | rfl | hkm
    · rcases hok.2 m hm k hkm with h0 | h0 | h0
      · omega
      · omega
      · rcases hexit with he | he
        · exact absurd he h0.1
        · omega
    · rfl
    · have := (hpre m (by omega) hkm).2; omega

/-- On ASCII runes, folding is Go's ASCII case rule: `lo` an upper-case letter and `hi` its
lower case. -/
theorem foldEquiv_ascii_rule : ((List.range 128).all fun a => (List.range 128).all fun b =>
    decide (a < b → ((65 ≤ a ∧ a ≤ 90 ∧ b = a + 32) ↔
      ∃ m, m < cycleLen (W32 a) ∧ foldIter m (W32 a) = W32 b))) = true := by
  decide +kernel

theorem foldEquiv_ascii (lo hi : w32) (h0 : 0 ≤ sint.Z lo) (hlt : sint.Z lo < sint.Z hi)
    (hhi : sint.Z hi < 128) :
    (65 ≤ sint.Z lo ∧ sint.Z lo ≤ 90 ∧ sint.Z hi = sint.Z lo + 32) ↔ foldEquiv lo hi := by
  have h := of_decide_eq_true (List.all_eq_true.1 (List.all_eq_true.1 foldEquiv_ascii_rule
    (sint.Z lo).toNat (List.mem_range.2 (by omega))) (sint.Z hi).toNat
    (List.mem_range.2 (by omega))) (by omega)
  have elo : W32 ((sint.Z lo).toNat : Int) = lo := by rw [Int.toNat_of_nonneg h0]; word
  have ehi : W32 ((sint.Z hi).toNat : Int) = hi := by rw [Int.toNat_of_nonneg (by omega)]; word
  rw [elo, ehi] at h
  rw [foldEquiv_iff_lt]
  constructor
  · intro hr
    obtain ⟨m, hm, he⟩ := h.1 (by omega)
    exact ⟨m, hm, he⟩
  · rintro ⟨m, hm, he⟩
    have := h.2 ⟨m, hm, he⟩
    omega

end unicode

end Perennial
