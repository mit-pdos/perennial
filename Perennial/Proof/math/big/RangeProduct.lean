/- Mathematical meaning of the inclusive integer product in Int.MulRange. -/
module

public import Perennial.Proof.math.big.ProductInputs

@[expose] public section

namespace Perennial.math.big

/-- Product of n consecutive integers starting at a. -/
def consecutive (a : Int) (n : Nat) : Int :=
  ((List.range n).map (fun i : Nat => a + i)).prod

/-- The inclusive product a · (a+1) · … · b. The empty product is one. -/
def rangeProduct (a b : Int) : Int := consecutive a (b - a + 1).toNat

theorem consecutive_succ (a : Int) (n : Nat) :
    consecutive a (n+1) = consecutive a n * (a+n) := by
  simp [consecutive, List.range_succ, List.prod_append]

theorem consecutive_add (a : Int) (m n : Nat) :
    consecutive a (m+n) = consecutive a m * consecutive (a+m) n := by
  induction n with
  | zero => simp [consecutive]
  | succ n ih =>
    rw [← Nat.add_assoc, consecutive_succ, ih, consecutive_succ, Int.mul_assoc,
      Int.natCast_add, Int.add_assoc]

theorem rangeProduct_split (a m b : Int) (ha : a ≤ m+1) (hb : m ≤ b) :
    rangeProduct a b = rangeProduct a m * rangeProduct (m+1) b := by
  unfold rangeProduct
  rw [show (b-a+1).toNat = (m-a+1).toNat + (b-(m+1)+1).toNat by omega, consecutive_add]
  rw [show a + ((m-a+1).toNat : Int) = m+1 by omega]

theorem rangeProduct_empty (a b : Int) (h : b < a) : rangeProduct a b = 1 := by
  unfold rangeProduct
  rw [show (b-a+1).toNat = 0 by omega]
  rfl

theorem rangeProduct_single (a : Int) : rangeProduct a a = a := by
  unfold rangeProduct
  rw [show (a-a+1).toNat = 1 by omega, consecutive_succ, show consecutive a 0 = 1 from rfl]
  simp

theorem rangeProduct_zero (a b : Int) (ha : a ≤ 0) (hb : 0 ≤ b) : rangeProduct a b = 0 := by
  rw [rangeProduct_split a 0 b (by omega) hb, rangeProduct_split a (-1) 0 (by omega) (by omega),
    show (-1 : Int)+1 = 0 by decide, rangeProduct_single, Int.mul_zero, Int.zero_mul]

theorem rangeProduct_pair (a b : Int) (h : a+1 = b) : rangeProduct a b = a*b := by
  rw [rangeProduct_split a a b (by omega) (by omega), h, rangeProduct_single, rangeProduct_single]

theorem rangeProduct_pos (a b : Int) (h : 0 < a) : 0 < rangeProduct a b := by
  unfold rangeProduct
  generalize (b-a+1).toNat = n
  induction n with
  | zero => exact Int.zero_lt_one
  | succ n ih =>
    rw [consecutive_succ]
    exact Int.mul_pos ih (by omega)

theorem consecutive_neg (a : Int) (n : Nat) :
    consecutive a n = (-1)^n * consecutive (-(a+n-1)) n := by
  induction n with
  | zero => simp [consecutive]
  | succ n ih =>
    rw [consecutive_succ, ih, Int.pow_succ]
    rw [show -(a+((n+1 : Nat) : Int)-1) = -(a+n) by omega]
    have h := consecutive_add (-(a+n)) 1 n
    rw [Nat.add_comm 1, show -(a+n) + ((1 : Nat) : Int) = -(a+n-1) by omega,
      consecutive_succ _ 0, show consecutive (-(a+n)) 0 = 1 from rfl] at h
    rw [h]
    simp only [Int.natCast_zero, Int.add_zero, Int.one_mul]
    grind

theorem rangeProduct_neg (a b : Int) (h : a ≤ b) :
    rangeProduct a b = if (b-a)%2 = 0 then -rangeProduct (-b) (-a) else rangeProduct (-b) (-a) := by
  unfold rangeProduct
  rw [consecutive_neg, show a+((b-a+1).toNat : Int)-1 = b by omega,
      show -a - -b + 1 = b-a+1 by omega, Int.neg_pow, Int.one_pow, Int.mul_one]
  split
  · rw [show (b-a+1).toNat % 2 = 1 by omega, Int.pow_one, Int.neg_one_mul]
  rw [show (b-a+1).toNat % 2 = 0 by omega, Int.pow_zero, Int.one_mul]

theorem range_even (a b : w64) (ha : sint.Z a ≤ sint.Z b) (hb : sint.Z b < 0) :
    ((b-a) &&& W64 1) = W64 0 ↔ (sint.Z b - sint.Z a) % 2 = 0 := by
  rw [← BitVec.toNat_inj, BitVec.toNat_and, show (W64 1).toNat = 1 from rfl, Nat.and_one_is_mod]
  word

noncomputable section

open Iris Iris.BI Iris.ProgramLogic Iris.Std

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

abbrev magnitudeRangeAt (p : Loc) (n : w64) (z : GoSlice) (zs : List w64) (a b : w64) : Prop :=
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ optionalStack p n ∗
        z ↦* zs ∗ ownSliceCap w64 z (DFrac.own 1) }}
      (App (App (App (Val (z @!! nat.ty @!! go!"mulRange")) (Val #p)) (Val #a)) (Val #b))
    {{ (r : GoSlice), RET #r; ∃ rs : List w64, optionalStack p n ∗
        r ↦* rs ∗ ownSliceCap w64 r (DFrac.own 1) ∗
        ⌜natNormalized rs ∧ natValue rs = rangeProduct (uint.Z a) (uint.Z b)⌝ }}

abbrev magnitudeRange : Prop :=
  ∀ (p : Loc) (n : w64) (z : GoSlice) (zs : List w64) (a b : w64),
    magnitudeRangeAt (GF := GF) (hG := hG) p n z zs a b

end

end Perennial.math.big
