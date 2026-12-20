/- Lucas sequences sampled at multiples of an index. -/
module

public import Perennial.Proof.math.big.LucasPrime

@[expose] public section

namespace Perennial.math.big

private theorem twoStep {motive : Nat → Prop} (zero : motive 0) (one : motive 1)
    (more : ∀ j, motive j → motive (j+1) → motive (j+2)) (k : Nat) : motive k := by
  suffices motive k ∧ motive (k+1) from this.1
  induction k with
  | zero => exact ⟨zero,one⟩
  | succ k ih => exact ⟨ih.2,more k ih.1 ih.2⟩

theorem lucas_stride (p : Int) (i d : Nat) :
    lucasV p (i+2*d) = lucasV p d * lucasV p (i+d) - lucasV p i := by
  suffices ∀ u ≥ d, lucasV p (u+d) + lucasV p (u-d) = lucasV p d * lucasV p u by
    have h := this (i+d) (by omega)
    rw [show i+d+d = i+2*d by omega,Nat.add_sub_cancel] at h
    omega
  induction d using twoStep with
  | zero => intro u _; simp [lucasV]; omega
  | one =>
    intro u hu
    obtain ⟨j,rfl⟩ : ∃ j, u = j+1 := ⟨u-1,by omega⟩
    rw [lucasV,Nat.add_sub_cancel,show j+1+1 = j+2 by omega,lucasV]; omega
  | more d ih ih' =>
    intro u hu
    have h := ih u (by omega)
    have g := ih' u (by omega)
    have back : lucasV p (u-d) = p*lucasV p (u-(d+1)) - lucasV p (u-(d+2)) := by
      rw [show u-d = u-(d+2)+2 by omega,lucasV,show u-(d+2)+1 = u-(d+1) by omega]
    rw [show u+(d+2) = u+d+2 by omega,lucasV,lucasV]
    rw [show u+(d+1) = u+d+1 by omega] at g
    grind

theorem lucas_multiple (p : Int) (d j : Nat) :
    lucasV p (d*j) = lucasV (lucasV p d) j := by
  induction j using twoStep with
  | zero => simp [lucasV]
  | one => simp [lucasV]
  | more j ih ih' =>
    rw [Nat.mul_add,Nat.mul_comm d 2,lucas_stride,← Nat.mul_succ,ih,ih',lucasV]

theorem lucas_congr (n a b : Int) (eq : a%n = b%n) (j : Nat) :
    lucasV a j % n = lucasV b j % n := by
  induction j using twoStep with
  | zero => rfl
  | one => exact eq
  | more j ih ih' =>
    rw [lucasV,lucasV,Int.sub_emod,Int.mul_emod,eq,ih,ih',← Int.mul_emod,← Int.sub_emod]

theorem lucas_two (j : Nat) : lucasV 2 j = 2 := by
  induction j using twoStep with
  | zero | one => rfl
  | more j h g => rw [lucasV,h,g]; decide

theorem lucas_neg_one (j : Nat) : lucasV (-1) j = if j%3 = 0 then 2 else -1 := by
  induction j using twoStep with
  | zero | one => rfl
  | more j h g => rw [lucasV,h,g]; split <;> split <;> split <;> omega

theorem lucas_period {p n : Int} {m k : Nat}
    (period : lucasV p m % n = 2%n) (dvd : m ∣ k) : lucasV p k % n = 2%n := by
  obtain ⟨j,rfl⟩ := dvd
  rw [lucas_multiple,lucas_congr _ _ _ period,lucas_two]

theorem lucas_three {p n : Int} {m k : Nat} (large : 3 < n)
    (one : lucasV p k % n = 1) (period : lucasV p m % n = 2%n)
    (j : Nat) (dvd : m ∣ k*j) : 3 ∣ j := by
  have h := lucas_period period (Nat.dvd_trans dvd (Nat.dvd_mul_left (k*j) 2))
  have neg : lucasV p (2*k)%n = (-1)%n := by
    rw [(lucas_double p k).1,Int.sub_emod,Int.mul_emod,one,
      Int.emod_eq_of_lt (by decide : (0:Int) ≤ 1*1) (by omega : (1:Int)*1 < n),
      Int.emod_eq_of_lt (by decide : (0:Int) ≤ 2) (by omega : (2:Int) < n)]; rfl
  rw [← Nat.mul_assoc,lucas_multiple,lucas_congr _ _ _ neg,lucas_neg_one] at h
  split at h
  · exact Nat.dvd_of_mod_eq_zero (by assumption)
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero] at h
  have := Int.le_of_dvd (by decide : (0:Int) < -(-1-2))
    (Int.dvd_neg.mpr (Int.dvd_of_emod_eq_zero h))
  omega

theorem lucas_period_dvd {p n : Int} {m k : Nat} (large : 3 < n)
    (one : lucasV p k % n = 1) (period : lucasV p m % n = 2%n)
    (r : Nat) (dvd : 3^r ∣ k) : 3^(r+1) ∣ m := by
  have aux (s : Nat) (ds : 3^s ∣ k) (dm : 3^s ∣ m) : 3^(s+1) ∣ m := by
    obtain ⟨j,hj⟩ := dm
    have d := lucas_three large one period j (by rw [hj]; exact Nat.mul_dvd_mul_right ds _)
    rw [hj,Nat.pow_succ]
    exact Nat.mul_dvd_mul_left _ d
  induction r with
  | zero => exact aux _ dvd (by simp)
  | succ r ih =>
    rw [Nat.pow_succ] at dvd
    exact aux _ dvd (ih (Nat.dvd_trans (Nat.dvd_mul_right _ _) dvd))

end Perennial.math.big
