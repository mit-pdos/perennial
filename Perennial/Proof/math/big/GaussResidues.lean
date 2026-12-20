/- Multiplication on the representatives 1 through (b-1)/2 modulo sign. -/
module

public import Perennial.Proof.math.big.JacobiSymbol

@[expose] public section

namespace Perennial.math.big.Gauss

def cancels (a b : Int) : Prop := ∀ z, b ∣ a*z → b ∣ z

variable {a b c : Int}

theorem cancels.flip (h : cancels a b) (hb : 0 < b) : cancels b a := by
  rintro z ⟨t,eq⟩
  obtain ⟨v,rfl⟩ := h t ⟨z,eq.symm⟩
  exact ⟨v,Int.eq_of_mul_eq_mul_left (Int.ne_of_gt hb) (by rw [eq]; grind)⟩

theorem cancels.factor (h : cancels (a*c) b) : cancels a b :=
  fun z hz => h z (by rw [Int.mul_comm a c,Int.mul_assoc]; exact Int.dvd_mul_of_dvd_right hz)

theorem cancels.reduce (h : cancels a b) : cancels (a%b) b := by
  intro z hz
  apply h
  rw [← Int.emod_add_mul_ediv a b,Int.add_mul,Int.mul_assoc]
  exact Int.dvd_add hz (Int.dvd_mul_right _ _)

theorem cancels.eq (h : cancels a b) (i j : Int) (hi : 0 ≤ i) (hj : 0 ≤ j)
    (ib : i < b) (jb : j < b) (eq : a*i%b = a*j%b) : i = j := by
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero,← Int.mul_sub] at eq
  have he := Int.emod_eq_zero_of_dvd (h _ (Int.dvd_of_emod_eq_zero eq))
  rw [← Int.emod_eq_emod_iff_emod_sub_eq_zero,Int.emod_eq_of_lt hi ib,Int.emod_eq_of_lt hj jb] at he
  exact he

def reps (b : Int) := (List.range' 1 (b/2).toNat).map (fun n : Nat => (n : Int))

theorem mem {i : Int} (_hb : 0 < b) : i ∈ reps b ↔ 0 < i ∧ i ≤ b/2 := by
  simp only [reps,List.mem_map,List.mem_range',Nat.one_mul]
  constructor
  · rintro ⟨j,⟨k,h,rfl⟩,rfl⟩; omega
  · intro h; exact ⟨i.toNat,⟨i.toNat-1,by omega,by omega⟩,by omega⟩

theorem nodup (b : Int) : (reps b).Nodup := by
  unfold reps List.Nodup
  rw [List.pairwise_map]
  exact List.Pairwise.imp_of_mem (fun _ _ h => by omega) (List.nodup_range' 1)

def fold (b r : Int) := if r ≤ b/2 then r else b-r

def parity (b r : Int) : Int := if r ≤ b/2 then 1 else -1

theorem residue (h : cancels a b) (hb : 0 < b) {i : Int} (hi : i ∈ reps b) :
    0 < a*i%b ∧ a*i%b < b := by
  rw [mem hb] at hi
  have lo := Int.emod_nonneg (a*i) (Int.ne_of_gt hb)
  refine ⟨?_,Int.emod_lt_of_pos _ hb⟩
  apply Classical.byContradiction; intro bad
  have e : 0 = a*i%b := by omega
  have := h.eq i 0 (by omega) (by omega) (by omega) (by omega)
    (by rw [← e,Int.mul_zero,Int.zero_emod])
  omega

theorem perm (h : cancels a b) (hb : 0 < b) :
    ((reps b).map (fun i => fold b (a*i%b))).Perm (reps b) := by
  apply List.Subperm.perm_of_length_le _ (by simp)
  apply List.subperm_of_subset
  · unfold List.Nodup; rw [List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ (nodup b)
    intro i j hi hj ne eq
    have ri := residue h hb hi
    have rj := residue h hb hj
    rw [mem hb] at hi hj
    have cases : a*i%b = a*j%b ∨ a*i%b = b-a*j%b := by
      unfold fold at eq; split at eq <;> split at eq <;> omega
    rcases cases with same|opposite
    · exact ne (h.eq i j (by omega) (by omega) (by omega) (by omega) same)
    have other : a*i%b = a*(b-j)%b := by
      rw [Int.mul_sub,Int.sub_emod,Int.mul_emod_left,Int.zero_sub,
        Int.neg_emod_eq_sub_emod,Int.emod_eq_of_lt (show 0 ≤ b-a*j%b by omega) (by omega),opposite]
    have := h.eq i (b-j) (by omega) (by omega) (by omega) (by omega) other
    omega
  intro v hv
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
  have := residue h hb hi
  rw [mem hb]
  unfold fold; split <;> omega

end Perennial.math.big.Gauss
