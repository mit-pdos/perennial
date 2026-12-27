/-
The pure facts of the proofs of `symMergeCmpFunc` and `stableCmpFunc`: joining sorted segments
(`SegLe`), and what the rotation at the heart of the SymMerge algorithm establishes
(`symMerge_rot`, and `symMerge_first`/`symMerge_last` for a side with one element).
-/
module

public import Perennial.Proof.slices.StableBasics
public import Perennial.Proof.slices.PdqSortBasics

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

namespace slices

section pure
variable {E : Type} (R : E → E → Prop)

/-- No element of `xs[c:b]` is less than an element of `xs[a:c]`. -/
def SegLe (xs : List E) (a c b : Nat) : Prop :=
  ∀ (i j : Nat) x y, a ≤ i → i < c → c ≤ j → j < b → xs[i]? = some x → xs[j]? = some y → ¬ R y x

theorem isSortedSeg_le [StrictWeakOrder R] {xs : List E} {st ed i j : Nat} {x y : E}
    (H : IsSortedSeg R xs st ed) (h1 : st ≤ i) (h2 : i ≤ j) (h3 : j < ed)
    (hi : xs[i]? = some x) (hj : xs[j]? = some y) : ¬ R y x := by
  by_cases h : i = j
  · subst h; rw [hi] at hj; cases hj; exact notR_refl R x
  · exact H i j x y ⟨⟨h1, by omega⟩, h3⟩ hi hj

theorem isSortedSeg_congr {xs xs' : List E} {st ed : Nat}
    (h : ∀ t : Nat, st ≤ t → t < ed → xs[t]? = xs'[t]?) (H : IsSortedSeg R xs st ed) :
    IsSortedSeg R xs' st ed := by
  intro i j x y hb hi hj
  rw [← h i (by omega) (by omega)] at hi
  rw [← h j (by omega) (by omega)] at hj
  exact H i j x y hb hi hj

theorem isSortedSeg_outside {xs xs' : List E} {st ed a b : Nat} (ho : OutsideSame xs xs' a b)
    (h : ed ≤ a ∨ b ≤ st) (H : IsSortedSeg R xs st ed) : IsSortedSeg R xs' st ed :=
  isSortedSeg_congr R (fun t h1 h2 => ho t (by omega)) H

theorem isSortedSeg_short {xs : List E} {st ed : Nat} (h : ed ≤ st + 1) :
    IsSortedSeg R xs st ed := by
  intro i j x y hb; omega

theorem isSortedSeg_join {xs : List E} {a c b : Nat} (h1 : IsSortedSeg R xs a c)
    (h2 : IsSortedSeg R xs c b) (h : SegLe R xs a c b) : IsSortedSeg R xs a b := by
  intro i j x y hb hi hj
  by_cases hj' : j < c
  · exact h1 i j x y ⟨hb.1, hj'⟩ hi hj
  by_cases hi' : i < c
  · exact h i j x y (by omega) hi' (by omega) hb.2 hi hj
  · exact h2 i j x y ⟨⟨by omega, by omega⟩, hb.2⟩ hi hj

/-- `SegLe` of two sorted segments from their adjacent elements. -/
theorem segLe_adj [StrictWeakOrder R] {xs : List E} {a c b : Nat} (h1 : IsSortedSeg R xs a c)
    (h2 : IsSortedSeg R xs c b)
    (h : ∀ x y, xs[c - 1]? = some x → xs[c]? = some y → ¬ R y x) : SegLe R xs a c b := by
  intro i j x y i1 i2 j1 j2 hi hj
  have lj := lookup_lt_Some hj
  obtain ⟨x', hx'⟩ := list_lookup_lt xs (c - 1) (by omega)
  obtain ⟨y', hy'⟩ := list_lookup_lt xs c (by omega)
  have a1 := isSortedSeg_le R h1 i1 (by omega : i ≤ c - 1) (by omega) hi hx'
  have a2 := isSortedSeg_le R h2 (Nat.le_refl c) j1 j2 hy' hj
  exact notR_trans R x x' y (notR_trans R x' y' y a2 (h x' y' hx' hy')) a1

/-- `SegLe` is kept by a permutation of either side. -/
theorem segLe_perm {xs xs' : List E} {a c b l r : Nat} (H : SegLe R xs a c b) (hp : xs ≡ₚ xs')
    (ho : OutsideSame xs xs' l r) (h : (l = a ∧ r = c) ∨ (l = c ∧ r = b))
    (hb : a ≤ c ∧ c ≤ b ∧ b ≤ xs.length) : SegLe R xs' a c b := by
  have key : ∀ (k : Nat) x, xs'[k]? = some x → ∃ k' : Nat, xs[k']? = some x ∧
      (a ≤ k ∧ k < c → a ≤ k' ∧ k' < c) ∧ (c ≤ k ∧ k < b → c ≤ k' ∧ k' < b) := by
    intro k x hk
    rcases outsideSame_lookup xs xs' l r k x ho hp (by omega) hk with ⟨_, h'⟩ | ⟨h1, k0, h2, h3⟩
    · exact ⟨k, h', id, id⟩
    · exact ⟨k0, h2, by omega, by omega⟩
  intro i j x y i1 i2 j1 j2 hi hj
  obtain ⟨i', hi', a1, -⟩ := key i x hi
  obtain ⟨j', hj', -, a2⟩ := key j y hj
  exact H i' j' x y (a1 ⟨i1, i2⟩).1 (a1 ⟨i1, i2⟩).2 (a2 ⟨j1, j2⟩).1 (a2 ⟨j1, j2⟩).2 hi' hj'

variable [SWO : StrictWeakOrder R]

/-- The rotation of the blocks `u₂ = [s, m)` and `v₁ = [m, e)` of the sorted `[a, m) = u₁ u₂` and
`[m, b) = v₁ v₂`, where every element of `v₁` is less than every element of `u₂` and no element of
`v₂` is less than one of `u₁`: it leaves `u₁ v₁` on the left and `u₂ v₂` on the right of
`s + (e - m)`, no element on the right being less than one on the left, and it is stable. -/
theorem symMerge_rot {xs xs' : List E} {a s m e b : Nat}
    (hb : a ≤ s ∧ s ≤ m ∧ m ≤ e ∧ e ≤ b ∧ b ≤ xs.length)
    (Hu : IsSortedSeg R xs a m) (Hv : IsSortedSeg R xs m b)
    (h1 : a < s → e < b → ∀ x y, xs[s - 1]? = some x → xs[e]? = some y → ¬ R y x)
    (h2 : s < m → m < e → ∀ x y, xs[s]? = some x → xs[e - 1]? = some y → R y x)
    (H : Reindexed (rotIdx s m e) xs xs') :
    IsSortedSeg R xs' a s ∧ IsSortedSeg R xs' s (s + (e - m)) ∧
    IsSortedSeg R xs' (s + (e - m)) e ∧ IsSortedSeg R xs' e b ∧ SegLe R xs' a (s + (e - m)) b ∧
    xs ≡ₚ xs' ∧ StableSame R xs xs' ∧ OutsideSame xs xs' a b := by
  obtain ⟨b1, b2, b3, b4, b5⟩ := hb
  have hR : ∀ (i j : Nat) x y, s ≤ i → i < m → m ≤ j → j < e →
      xs[i]? = some x → xs[j]? = some y → R y x := by
    intro i j x y i1 i2 j1 j2 hi hj
    obtain ⟨x0, hx0⟩ := list_lookup_lt xs s (by omega)
    obtain ⟨y0, hy0⟩ := list_lookup_lt xs (e - 1) (by omega)
    apply Classical.byContradiction
    intro hn
    have c1 := isSortedSeg_le R Hv j1 (by omega : j ≤ e - 1) (by omega) hj hy0
    have c2 := isSortedSeg_le R Hu b1 i1 i2 hx0 hi
    exact notR_trans R x0 y y0 c1 (notR_trans R x0 x y hn c2)
      (h2 (by omega) (by omega) x0 y0 hx0 hy0)
  refine ⟨?_, ?_, ?_, ?_, ?_, H.rot_perm b2 b3 (by omega), H.rot_stable R b2 b3 (by omega) hR, ?_⟩
  · intro i j x y hij hi hj
    rw [H.2, rotIdx_lo (by omega) b2 b3] at hi hj
    exact Hu i j x y ⟨hij.1, by omega⟩ hi hj
  · intro i j x y hij hi hj
    rw [H.2, rotIdx_snd (by omega) (by omega)] at hi hj
    exact Hv _ _ x y ⟨⟨by omega, by omega⟩, by omega⟩ hi hj
  · intro i j x y hij hi hj
    rw [H.2, rotIdx_fst (by omega) (by omega)] at hi hj
    exact Hu _ _ x y ⟨⟨by omega, by omega⟩, by omega⟩ hi hj
  · intro i j x y hij hi hj
    rw [H.2, rotIdx_hi (by omega) b2 b3] at hi hj
    exact Hv i j x y ⟨⟨by omega, by omega⟩, by omega⟩ hi hj
  · intro i j x y i1 i2 j1 j2 hi hj
    rw [H.2] at hi hj
    by_cases hi' : i < s
    · rw [rotIdx_lo hi' b2 b3] at hi
      by_cases hj' : j < e
      · rw [rotIdx_fst j1 hj'] at hj
        exact Hu i _ x y ⟨⟨i1, by omega⟩, by omega⟩ hi hj
      · rw [rotIdx_hi (by omega) b2 b3] at hj
        have lj := lookup_lt_Some hj
        obtain ⟨x', hx'⟩ := list_lookup_lt xs (s - 1) (by omega)
        obtain ⟨y', hy'⟩ := list_lookup_lt xs e (by omega)
        have c1 := isSortedSeg_le R Hu i1 (by omega : i ≤ s - 1) (by omega) hi hx'
        have c2 := isSortedSeg_le R Hv b3 (by omega : e ≤ j) j2 hy' hj
        exact notR_trans R x x' y (notR_trans R x' y' y c2
          (h1 (by omega) (by omega) x' y' hx' hy')) c1
    · rw [rotIdx_snd (by omega) i2] at hi
      by_cases hj' : j < e
      · rw [rotIdx_fst j1 hj'] at hj
        exact R_antisym R x y (hR _ _ y x (by omega) (by omega) (by omega) (by omega) hj hi)
      · rw [rotIdx_hi (by omega) b2 b3] at hj
        exact Hv _ j x y ⟨⟨by omega, by omega⟩, j2⟩ hi hj
  · intro t ht
    rw [H.2]
    by_cases h : t < s
    · rw [rotIdx_lo h b2 b3]
    · rw [rotIdx_hi (by omega) b2 b3]

/-- The insertion of `xs[a]` into the sorted `[a+1, b)`, before the index `i`. -/
theorem symMerge_first {xs xs' : List E} {a i b : Nat}
    (hb : a + 1 ≤ i ∧ i ≤ b ∧ b ≤ xs.length) (Hv : IsSortedSeg R xs (a + 1) b)
    (h1 : a + 1 < i → ∀ x y, xs[a]? = some x → xs[i - 1]? = some y → R y x)
    (h2 : i < b → ∀ x y, xs[a]? = some x → xs[i]? = some y → ¬ R y x)
    (H : Reindexed (rotIdx a (a + 1) i) xs xs') :
    IsSortedSeg R xs' a b ∧ xs ≡ₚ xs' ∧ StableSame R xs xs' ∧ OutsideSame xs xs' a b := by
  obtain ⟨-, s1, s2, s3, sl, hp, hs, ho⟩ := symMerge_rot R (s := a) (by omega)
    (isSortedSeg_short R (Nat.le_refl _)) Hv (by omega) (fun _ => h1) H
  refine ⟨isSortedSeg_join R s1 ?_ sl, hp, hs, ho⟩
  by_cases hi : i < b
  · refine isSortedSeg_join R s2 s3 (segLe_adj R s2 s3 ?_)
    intro x y hx hy
    rw [H.2, rotIdx_fst (by omega) (by omega)] at hx
    rw [H.2, rotIdx_hi (Nat.le_refl _) (by omega) (by omega)] at hy
    rw [show i - 1 - (i - (a + 1)) = a by omega] at hx
    exact h2 hi x y hx hy
  · exact isSortedSeg_short R (by omega)

/-- The insertion of `xs[m]` into the sorted `[a, m)`, before the index `i`. -/
theorem symMerge_last {xs xs' : List E} {a i m : Nat}
    (hb : a ≤ i ∧ i ≤ m ∧ m + 1 ≤ xs.length) (Hu : IsSortedSeg R xs a m)
    (h1 : a < i → ∀ x y, xs[i - 1]? = some x → xs[m]? = some y → ¬ R y x)
    (h2 : i < m → ∀ x y, xs[i]? = some x → xs[m]? = some y → R y x)
    (H : Reindexed (rotIdx i m (m + 1)) xs xs') :
    IsSortedSeg R xs' a (m + 1) ∧ xs ≡ₚ xs' ∧ StableSame R xs xs' ∧
      OutsideSame xs xs' a (m + 1) := by
  obtain ⟨s0, s1, s2, -, sl, hp, hs, ho⟩ := symMerge_rot R (s := i) (e := m + 1) (b := m + 1)
    (by omega) Hu (isSortedSeg_short R (Nat.le_refl _)) (by omega)
    (fun h _ x y hx hy => h2 h x y hx (by simpa using hy)) H
  refine ⟨isSortedSeg_join R ?_ s2 sl, hp, hs, ho⟩
  by_cases hi : a < i
  · refine isSortedSeg_join R s0 s1 (segLe_adj R s0 s1 ?_)
    intro x y hx hy
    rw [H.2, rotIdx_lo (by omega) (by omega) (by omega)] at hx
    rw [H.2, rotIdx_snd (Nat.le_refl _) (by omega), show i - i + m = m by omega] at hy
    exact h1 hi x y hx hy
  · exact isSortedSeg_short R (by omega)

end pure

/-- A multiple of `d` below `a + d`, for a multiple `a` of `d`, is `a` or at most `a - d`. -/
theorem dvd_lt_add {d a st : Nat} (hd : d ∣ a) (hs : d ∣ st) (h : st < a + d) :
    st = a ∨ st + d ≤ a := by
  obtain ⟨p, rfl⟩ := hd
  obtain ⟨q, rfl⟩ := hs
  have hq : q < p + 1 := by
    apply Classical.byContradiction
    intro hn
    have := Nat.mul_le_mul_left d (by omega : p + 1 ≤ q)
    rw [Nat.mul_add] at this
    omega
  by_cases e : q = p
  · exact Or.inl (by rw [e])
  · right
    have := Nat.mul_le_mul_left d (by omega : q + 1 ≤ p)
    rw [Nat.mul_add] at this
    omega

/-- The midpoint `int(uint(x+y) >> 1)`. -/
theorem sint_mid (x y : w64) (hx : 0 ≤ sint.Z x) (hy : 0 ≤ sint.Z y)
    (h : sint.Z x + sint.Z y < 2 ^ 63) :
    sint.Z ((x + y) >>> W64 1) = (sint.Z x + sint.Z y) / 2 := by
  have e : ∀ z : w64, z >>> W64 1 = z / (2 : w64) := by
    intro z
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.ushiftRight_eq', show (W64 1).toNat = 1 from rfl, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow, BitVec.toNat_udiv]
    rfl
  rw [e]
  word

end slices

end Perennial
end
