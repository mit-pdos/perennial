/- Products of signs on a half system of residues. -/
module

public import Perennial.Proof.math.big.GaussResidues

@[expose] public section

namespace Perennial.math.big.Gauss

def prod (l : List Int) (f : Int → Int) : Int := (l.map f).prod

@[simp] theorem prod_nil (f : Int → Int) : prod [] f = 1 := rfl
@[simp] theorem prod_cons (x : Int) (l : List Int) (f : Int → Int) :
    prod (x::l) f = f x * prod l f := by simp [prod]

theorem prod_const (l : List Int) (v : Int) : prod l (fun _ => v) = v^l.length := by
  induction l with
  | nil => simp
  | cons a l ih => rw [prod_cons,ih,List.length_cons,Int.pow_succ,Int.mul_comm]

theorem prod_congr {l : List Int} {f g : Int → Int} (h : ∀ i ∈ l, f i = g i) :
    prod l f = prod l g := by rw [prod,prod,List.map_congr_left h]

theorem prod_mul (l : List Int) (f g : Int → Int) :
    prod l (fun i => f i * g i) = prod l f * prod l g := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [prod_cons,ih]; grind

theorem prod_swap (l m : List Int) (f : Int → Int → Int) :
    prod l (fun i => prod m (f i)) = prod m (fun j => prod l (fun i => f i j)) := by
  induction l with
  | nil => simp [prod_const,Int.one_pow]
  | cons x l ih => simp only [prod_cons,prod_mul,ih]

theorem prod_perm {l m : List Int} (h : l.Perm m) (f : Int → Int) :
    prod l f = prod m f := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp [ih]
  | swap a b l => simp only [prod_cons]; grind
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

variable {a b c : Int}

theorem prod_fold (h : cancels a b) (hb : 0 < b) (f : Int → Int) :
    prod (reps b) (fun i => f (fold b (a*i%b))) = prod (reps b) f := by
  simpa only [prod,List.map_map,Function.comp_def] using prod_perm (perm h hb) f

def symbol (a b : Int) := prod (reps b) (fun i => parity b (a*i%b))

theorem symbol_mod (a b : Int) : symbol (a%b) b = symbol a b := by
  unfold symbol; apply prod_congr; intro i _
  rw [Int.mul_emod,Int.emod_emod,← Int.mul_emod]

theorem parity_mul (h : cancels a b) (g : cancels c b) (hb : 0 < b) (odd : b%2 = 1)
    {i : Int} (hi : i ∈ reps b) :
    parity b (c*a*i%b) = parity b (c*fold b (a*i%b)%b) * parity b (a*i%b) := by
  have hf : fold b (a*i%b) ∈ reps b :=
    (perm h hb).mem_iff.mp (List.mem_map.mpr ⟨i,hi,rfl⟩)
  have hr := residue g hb hf
  have reduce : c*(a*i)%b = c*(a*i%b)%b := by rw [Int.mul_emod c (a*i%b),Int.emod_emod,← Int.mul_emod]
  rw [Int.mul_assoc,reduce]
  by_cases low : a*i%b ≤ b/2
  · rw [fold,ite_eq_left low,show parity b (a*i%b) = 1 by rw [parity,ite_eq_left low],Int.mul_one]
  rw [fold,ite_eq_right low,Int.mul_sub,Int.sub_emod,Int.mul_emod_left,Int.zero_sub,
    Int.neg_emod_eq_sub_emod] at hr ⊢
  have hv := Int.emod_lt_of_pos (c*(a*i%b)) hb
  have nn := Int.emod_nonneg (c*(a*i%b)) (Int.ne_of_gt hb)
  have nz : c*(a*i%b)%b ≠ 0 := by intro e; rw [e,Int.sub_zero,Int.emod_self] at hr; omega
  rw [Int.emod_eq_of_lt (show 0 ≤ b-c*(a*i%b)%b by omega) (by omega)]
  unfold parity; split <;> split <;> omega

theorem symbol_mul (h : cancels a b) (g : cancels c b) (hb : 0 < b) (odd : b%2 = 1) :
    symbol (c*a) b = symbol c b * symbol a b := by
  unfold symbol
  rw [← prod_fold h hb (fun i => parity b (c*i%b)),← prod_mul]
  exact prod_congr fun _ hi => parity_mul h g hb odd hi

def signPow (z : Int) : Int := if z%2 = 0 then 1 else -1

theorem sign_add (i j : Int) : signPow (i+j) = signPow i * signPow j := by
  unfold signPow; split <;> split <;> split <;> omega

theorem sign_sq (i : Int) : signPow i * signPow i = 1 := by
  unfold signPow; split <;> decide

theorem sign_nat (n : Nat) : signPow n = (-1 : Int)^n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Int.natCast_succ,sign_add,ih,Int.pow_succ]; rfl

theorem prod_sign_sq (l : List Int) : prod l signPow * prod l signPow = 1 := by
  rw [← prod_mul]
  simp only [sign_sq,prod_const,Int.one_pow]

theorem prefix_aux (n : Nat) (k : Int) (hk : 0 ≤ k) :
    prod ((List.range' 1 n).map (fun i : Nat => (i:Int))) (fun i => if i ≤ k then -1 else 1) =
      signPow (if k ≤ n then k else n) := by
  induction n with
  | zero => simp [prod,signPow]; split <;> omega
  | succ n ih =>
    rw [List.range'_concat,List.map_append,prod,List.map_append,List.prod_append,← prod,ih]
    simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,Int.mul_one,
      Nat.one_mul,Int.natCast_add,Int.natCast_succ]
    by_cases h : k ≤ n
    · rw [ite_eq_left h,ite_eq_right (by omega),ite_eq_left (by omega),Int.mul_one]
    rw [ite_eq_right h,ite_eq_left (by omega)]
    have eq : (if k ≤ (n:Int)+1 then k else n+1 : Int) = n+1 := by split <;> omega
    rw [eq,sign_add]; rfl

theorem prod_prefix (b k : Int) (lo : 0 ≤ k) (hi : k ≤ b/2) :
    prod (reps b) (fun i => if i ≤ k then -1 else 1) = signPow k := by
  unfold reps; rw [prefix_aux _ _ lo,ite_eq_left (by omega)]

theorem two (hb : 0 < b) (odd : b%2 = 1) :
    symbol 2 b = if b%8 = 3 ∨ b%8 = 5 then -1 else 1 := by
  have eq : symbol 2 b = prod (reps b) (fun i => (-1) * (if i ≤ b/4 then -1 else 1)) := by
    apply prod_congr
    intro i hi
    rw [mem hb] at hi
    rw [parity,Int.emod_eq_of_lt (by omega) (by omega)]
    split <;> split <;> omega
  rw [eq,prod_mul,prod_const,prod_prefix _ _ (by omega) (by omega),← sign_nat,← sign_add]
  simp only [reps,List.length_map,List.length_range',Int.toNat_of_nonneg (show 0 ≤ b/2 by omega)]
  unfold signPow; split <;> split <;> omega

end Perennial.math.big.Gauss
