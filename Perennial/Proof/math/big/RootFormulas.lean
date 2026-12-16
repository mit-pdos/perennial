/- Modular square roots for the two direct exponentiation cases. -/
module

public import Perennial.Proof.math.big.MontgomeryPower

@[expose] public section

namespace Perennial.math.big

def root3 (x p : Int) : Int := x^((p+1)/4).toNat % p

def root5 (x p : Int) : Int :=
  let a := (x*2)^(p/8).toNat % p
  let b := (a*a % p * (x*2)) % p
  ((b-1)*x % p * a) % p

theorem root3_square (x p : Int) (hp : 0 < p) (h3 : p%4 = 3)
    (hx : x^((p-1)/2).toNat % p = 1 % p) :
    root3 x p ^ 2 % p = x % p := by
  unfold root3
  rw [pow_congr_mod (Int.emod_emod _ p), ← Int.pow_mul,
    show ((p+1)/4).toNat * 2 = ((p-1)/2).toNat + 1 by omega,
    Int.pow_succ, Int.mul_emod, hx, ← Int.mul_emod, Int.one_mul]

theorem root5_square (x p : Int) (hp : 0 < p) (h5 : p%8 = 5)
    (hx : x^((p-1)/2).toNat % p = 1 % p)
    (ht : (2 : Int)^((p-1)/2).toNat % p = -1 % p) :
    root5 x p ^ 2 % p = x % p := by
  let e := (p/8).toNat
  let a := (x*2)^e % p
  let b := a*a*(x*2)
  have h : b % p = (x*2)^(e*2+1) % p := by
    unfold b a
    rw [Int.pow_succ,Int.pow_mul,Int.pow_succ,Int.pow_one,Int.mul_emod,← Int.mul_emod ((x*2)^e),← Int.mul_emod]
  have hb : b^2 % p = -1 % p := by
    rw [pow_congr_mod h, ← Int.pow_mul,
      show (e*2+1)*2 = ((p-1)/2).toNat by unfold e; omega,
      Int.mul_pow, Int.mul_emod, hx, ht, ← Int.mul_emod, Int.one_mul]
  have hr : root5 x p = ((b-1)*x*a) % p := by
    change ((a*a % p * (x*2) % p - 1)*x % p * a) % p = _
    unfold b
    have reduce (u v : Int) : (u%p)*v%p = u*v%p := by
      rw [Int.mul_emod,Int.emod_emod,← Int.mul_emod]
    rw [reduce,reduce,Int.mul_emod _ a,Int.mul_emod _ x,Int.emod_sub_emod,← Int.mul_emod _ x,← Int.mul_emod]
  have identity : ((b-1)*x*a)^2 = (b^2+1)*(x*a)^2 - b^2*x := by
    unfold b; grind
  rw [hr, pow_congr_mod (Int.emod_emod _ p), identity, Int.sub_emod,
    Int.mul_emod, Int.add_emod, hb, ← Int.add_emod,
    Int.mul_emod (b^2) x, hb, ← Int.mul_emod (-1) x]
  simp
  rw [Int.neg_emod_eq_sub_emod, Int.sub_emod_emod, Int.sub_emod_left]; simp

end Perennial.math.big
