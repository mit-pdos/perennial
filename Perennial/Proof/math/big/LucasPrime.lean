/- Lucas sequences over an odd prime modulus. -/
module

public import Perennial.Proof.math.big.PascalShift
public import Perennial.Proof.math.big.LucasState

@[expose] public section

namespace Perennial.math.big

namespace OddPrime

variable {n : Int}

theorem cancel_two (hp : OddPrime n) : Gauss.cancels 2 n := by
  have large := hp.large
  have odd := hp.odd
  exact Gauss.cancel_prime hp (fun d => by have := Int.le_of_dvd (by decide : (0:Int)<2) d; omega)

theorem cancel_mod {a b c : Int} (h : Gauss.cancels a n)
    (e : a*b%n = a*c%n) : b%n = c%n := by
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero,← Int.mul_sub] at e
  exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
    (Int.emod_eq_zero_of_dvd (h _ (Int.dvd_of_emod_eq_zero e)))

theorem lucas_shift (hp : OddPrime n) (p : Int) (j : Nat) :
    (-p * lucasV p j + 2 * lucasV p (n.toNat+j)) % n =
      jacobiSymbol (p*p-4) n * (-p * lucasV p j + 2 * lucasV p (j+1)) % n := by
  let f := fun k => lucasV p (k+j)
  have eigen : Pascal.step (-p) (Pascal.step (-p) f) = fun i => (p*p-4) * f i := by
    funext i
    unfold Pascal.step f
    rw [show i+1+1+j = i+j+2 by omega,show i+1+j = i+j+1 by omega,lucasV]
    grind
  have he := hp.shift (-p) f
  have large := hp.large
  have odd := hp.odd
  conv at he => lhs; rw [show n.toNat = 2*((n-1)/2).toNat+1 by omega,
    Pascal.eigen _ _ _ eigen,Int.mul_emod,hp.residues.euler,← Int.mul_emod]
  simpa only [Pascal.step,f,Nat.zero_add,Nat.one_add] using he.symm

theorem lucas_index (hp : OddPrime n) (p : Int) :
    lucasV p n.toNat % n = p % n := by
  have h := hp.lucas_shift p 0
  simp only [Nat.add_zero,lucasV] at h
  rw [show -p*2+2*p = 0 by grind,Int.mul_zero,Int.zero_emod,
    show -p*2+2*lucasV p n.toNat = 2*(lucasV p n.toNat-p) by grind] at h
  apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
  exact Int.emod_eq_zero_of_dvd (hp.cancel_two _ (Int.dvd_of_emod_eq_zero h))

theorem lucas_next (hp : OddPrime n) (p : Int) :
    (2*lucasV p (n.toNat+1))%n = (p*p+jacobiSymbol (p*p-4) n * (p*p-4))%n := by
  have h := hp.lucas_shift p 1
  change (-p*p+2*lucasV p (n.toNat+1))%n = (jacobiSymbol (p*p-4) n * (-p*p+2*(p*p-2)))%n at h
  rw [show -p*p+2*(p*p-2) = p*p-4 by grind] at h
  rw [Int.add_emod,← h,← Int.add_emod]
  congr 1; grind

theorem lucas_end (hp : OddPrime n) (p : Int) (neg : jacobiSymbol (p*p-4) n = -1) :
    lucasV p (n.toNat+1)%n = 2%n := by
  have h := hp.lucas_next p
  apply cancel_mod hp.cancel_two
  rw [h,neg,show p*p + -1*(p*p-4) = 2*2 by grind]

theorem divides_square (hp : OddPrime n) (x : Int) (h : x*x%n = 0) : x%n = 0 := by
  by_cases d : n ∣ x
  · exact Int.emod_eq_zero_of_dvd d
  exact Int.emod_eq_zero_of_dvd (Gauss.cancel_prime hp d _ (Int.dvd_of_emod_eq_zero h))

theorem plus_minus (hp : OddPrime n) (x : Int) (h : x*x%n = 4%n) :
    x%n = 2%n ∨ x%n = -2%n := by
  have d : n ∣ (x-2)*(x+2) := by
    rw [show (x-2)*(x+2) = x*x-4 by grind]
    exact Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h)
  by_cases e : n ∣ x-2
  · exact .inl (Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd e))
  right; rw [Int.emod_eq_emod_iff_emod_sub_eq_zero,Int.sub_neg]
  exact Int.emod_eq_zero_of_dvd (Gauss.cancel_prime hp e _ d)

theorem lucas_initial (hp : OddPrime n) (p : Int)
    (h : lucasTerm n p 0 = 2 ∨ lucasTerm n p 0 = n-2) : lucasInitial n p := by
  let k := lucasIndex n 0
  let x := lucasV p k
  let y := lucasV p (k+1)
  have hx : x*x%n = 4%n := by
    change x%n = 2 ∨ x%n = n-2 at h
    rw [Int.mul_emod]
    rcases h with e|e
    · rw [e]; rfl
    rw [e,show (n-2)*(n-2) = 4 + n*(n-4) by grind,Int.add_mul_emod_self_left]
  have norm : x*x+y*y-p*x*y = 4-p*p := lucas_norm p k
  refine ⟨h,Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (hp.divides_square _ ?_)⟩
  change (p*x-2*y)*(p*x-2*y)%n = 0
  rw [show (p*x-2*y)*(p*x-2*y) = (p*p-4)*(x*x-4) by grind,
    Int.mul_emod,Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hx,Int.mul_zero,Int.zero_emod]

theorem last_index (hp : OddPrime n) :
    lucasIndex n (n+1).trailingZeros = n.toNat+1 := by
  have large := hp.large
  have hh := Int.mul_ediv_cancel' (Int.two_pow_trailingZeros_dvd (show n+1 ≠ 0 by omega))
  have ho := (oddPart_bounds (n+1) (by omega)).1
  have eq : oddPart (n+1) * 2^(n+1).trailingZeros = n+1 := by
    rw [Int.mul_comm,oddPart,Int.shiftRight_eq_div_pow]; exact hh
  unfold lucasIndex
  apply Int.ofNat_inj.mp
  rw [Int.natCast_mul,Int.toNat_of_nonneg (by omega),Int.natCast_pow,Int.cast_ofNat_Int,eq]
  omega

theorem lucas_last (hp : OddPrime n) (p : Int) (neg : jacobiSymbol (p*p-4) n = -1) :
    lucasTerm n p (n+1).trailingZeros = 2 := by
  have := hp.large
  have := hp.odd
  rw [lucasTerm,hp.last_index,hp.lucas_end p neg,Int.emod_eq_of_lt (by decide) (by omega)]

theorem lucas_pass (hp : OddPrime n) (large : 5 ≤ n) (p : Int)
    (neg : jacobiSymbol (p*p-4) n = -1) : lucasPass n p := by
  have desc : ∀ t ≤ (n+1).trailingZeros, lucasTerm n p t = 2 ∨
      (t < (n+1).trailingZeros ∧ lucasTerm n p t = n-2) → lucasPass n p := by
    intro t
    induction t with
    | zero =>
      intro _ h
      exact .inl (hp.lucas_initial p (h.imp_right And.right))
    | succ t ih =>
      intro bound hit
      let v := lucasTerm n p t
      have range : 0 ≤ v ∧ v < n := ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
      have next : v*v%n = (lucasTerm n p (t+1)+2)%n := by
        rw [lucasTerm.next,Int.add_emod,Int.emod_emod,← Int.add_emod,Int.sub_add_cancel]
      rcases hit with h | ⟨lt,h⟩
      · rw [h] at next
        have either := hp.plus_minus v next
        rw [Int.emod_eq_of_lt range.1 range.2,Int.emod_eq_of_lt (by decide) (by omega),
          Int.neg_emod_eq_sub_emod,Int.emod_eq_of_lt (by omega) (by omega)] at either
        exact ih (by omega) (either.imp_right (fun e => ⟨bound,e⟩))
      rw [h,Int.sub_add_cancel,Int.emod_self] at next
      have z := hp.divides_square v next
      rw [Int.emod_eq_of_lt range.1 range.2] at z
      exact .inr ⟨t,by omega,z⟩
  exact desc _ (Nat.le_refl _) (.inl (hp.lucas_last p neg))

end OddPrime

end Perennial.math.big
