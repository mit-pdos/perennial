/- Recursive unsigned range products use a balanced split and share a stack. -/
module

public import Perennial.Proof.math.big.RangeProduct
public import Perennial.Proof.math.big.ProductInputs
public import Perennial.Proof.math.big.Karatsuba
public import Perennial.Spec.math.big.nat__mul
public import Perennial.Spec.math.big.nat__setUint64
public import Perennial.Spec.math.big.getStack
public import Perennial.Spec.math.big.stack__free
public import Perennial.Spec.math.big.Int__SetInt64

@[expose] public section

noncomputable section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

variable [package_sem : math.big.Assumptions]

set_option maxHeartbeats 2200000 in
theorem wp_magnitudeRangeAt
    (wp_set : nat.setUint64.spec (GF := GF) (hG := hG))
    (wp_get : getStack.spec (GF := GF) (hG := hG))
    (wp_free : stack.free.spec (GF := GF) (hG := hG))
    (wp_mul : nat.mul.spec (GF := GF) (hG := hG))
    (p : Loc) (n : w64) (z : GoSlice) (zs : List w64) (a b : w64) :
    magnitudeRangeAt (GF := GF) (hG := hG) p n z zs a b := by
  generalize hlen : (uint.Z b - uint.Z a).toNat = N
  induction N using Nat.strongRecOn generalizing p n z zs a b with
  | ind N ih =>
  unfold magnitudeRangeAt
  wp_start as ⟨Hp, Hz, Hc⟩
  wp_auto
  wp_apply wp_with_defer as %defer Hdefer
  by_cases ha : a = W64 0
  · rw [decide_eq_true ha]
    wp_auto
    wp_method_call
    wp_auto
    wp_apply wp_set z zs (W64 0) $$ [$Hz $Hc] as %r ⟨Hr, Hrc, -⟩
    iapply HΦ
    iexists []
    iframe
    ipureintro
    rw [rangeProduct_zero _ _ (by word) (by word)]
    exact ⟨by unfold natNormalized; decide, rfl⟩
  rw [decide_eq_false ha]
  wp_auto
  by_cases hab : uint.Z b < uint.Z a
  · rw [decide_eq_true hab]
    wp_auto
    wp_method_call
    wp_auto
    wp_apply wp_set z zs (W64 1) $$ [$Hz $Hc] as %r ⟨Hr, Hrc, -⟩
    iapply HΦ
    iexists [W64 1]
    iframe
    ipureintro
    rw [rangeProduct_empty _ _ hab]
    exact ⟨by unfold natNormalized; decide, rfl⟩
  rw [decide_eq_false hab]
  wp_auto
  by_cases he : a = b
  · rw [decide_eq_true he]
    wp_auto
    wp_method_call
    wp_auto
    wp_apply wp_set z zs a $$ [$Hz $Hc] as %r ⟨Hr, Hrc, -⟩
    rw [ite_eq_right ha]
    iapply HΦ
    iexists [a]
    iframe
    ipureintro
    rw [← he, rangeProduct_single]
    simp [natNormalized, natValue]; word
  rw [decide_eq_false he]
  wp_auto
  by_cases hpair : a + W64 1 = b
  · rw [decide_eq_true hpair]
    wp_auto
    wp_apply wp_set slice.nil [] a as %x ⟨Hx, Hxc, -⟩
    · isplitr
      · iapply ownSlice_nil
      iapply ownSliceCap_nil
    wp_apply wp_set slice.nil [] b as %y ⟨Hy, Hyc, -⟩
    · isplitr
      · iapply ownSlice_nil
      iapply ownSliceCap_nil
    have hb : b ≠ W64 0 := by word
    rw [ite_eq_right ha, ite_eq_right hb]
    wp_method_call
    wp_auto
    have h := wp_mul p n z x y zs [a] [b] (some (DFrac.own 1)) (some (DFrac.own 1))
      (by simp [sameInput]) (by simp [sameInput])
    simp only [magnitudeMulAt, productOperand] at h
    wp_apply h $$ [$Hp $Hz $Hc $Hx $Hxc $Hy $Hyc] as %r ⟨%rs, Hp, Hr, Hrc, -, -, %hr⟩
    iapply HΦ
    iexists rs
    iframe
    ipureintro
    rw [rangeProduct_pair _ _ (by word)]
    simpa [natValue] using hr
  rw [decide_eq_false hpair]
  wp_auto
  let m := a + (b-a) / W64 2
  have hm : uint.Z a ≤ uint.Z m ∧ uint.Z m < uint.Z b := by unfold m; word
  have hm' : uint.Z (m + W64 1) = uint.Z m + 1 := by word
  have left := ih (uint.Z m - uint.Z a).toNat (by omega)
  have right := ih (uint.Z b - uint.Z (m + W64 1)).toNat (by omega)
  wp_if_destruct
  focus
    wp_apply wp_get as %s Hs
    ihave %hs : ⌜s ≠ null⌝ $$ [Hs]
    · unfold ownStack
      icases Hs with ⟨%b, %ws, Hs, -⟩
      iapply typedPointsto_not_null $$ Hs
    let ptr := s
    let len := W64 0
    ihave Hstack : (optionalStack ptr len : IProp GF) $$ [Hs]
    · unfold optionalStack ptr len
      rw [ite_eq_right hs]
      iexact Hs
  rotate_left
  focus
    let ptr := p
    let len := n
    irename Hp => Hstack
  rotate_left
  all_goals
    wp_apply left ptr len slice.nil [] a m rfl $$ [Hstack] as %x ⟨%xs, Hstack, Hx, Hxc, %hx⟩
    · iframe
      isplitr
      · iapply ownSlice_nil
      iapply ownSliceCap_nil
    wp_apply right ptr len slice.nil [] (m + W64 1) b rfl $$ [Hstack] as %y ⟨%ys, Hstack, Hy, Hyc, %hy⟩
    · iframe
      isplitr
      · iapply ownSlice_nil
      iapply ownSliceCap_nil
  focus
    rw (occs := .pos [2]) [method_unfold]
    wp_auto
  rotate_left
  focus
    wp_method_call
    wp_auto
  rotate_left
  all_goals
    have mul : magnitudeMulAt (GF := GF) (hG := hG) ptr len z x y zs xs ys
        (some (DFrac.own 1)) (some (DFrac.own 1)) := by
      apply wp_mul ptr len z x y zs xs ys (some (DFrac.own 1)) (some (DFrac.own 1))
        (by simp [sameInput]) (by simp [sameInput])
    have h := mul
    simp only [magnitudeMulAt, productOperand] at h
    wp_apply h $$ [$Hstack $Hz $Hc $Hx $Hxc $Hy $Hyc] as %r ⟨%rs, Hstack, Hr, Hrc, -, -, %hr⟩
    have result : natNormalized rs ∧ natValue rs = rangeProduct (uint.Z a) (uint.Z b) := by
      refine ⟨hr.1, ?_⟩
      rw [hr.2, hx.2, hy.2, hm', rangeProduct_split (uint.Z a) (uint.Z m) (uint.Z b)
        (by omega) (by omega)]
  focus
    iunfold optionalStack at Hstack
    rw [ite_eq_right (show ptr ≠ null from hs)]
    wp_apply wp_free ptr len $$ [$Hstack]
    iapply HΦ
    iexists rs
    iframe
    ipureintro; exact result
  iapply HΦ
  iexists rs
  iframe
  ipureintro; exact result

/-- The signed wrapper uses the parity of b-a when the interval is
negative. Unsigned conversion of -a includes the minimum int64 input. -/
theorem wp_magnitudeRange
    (wp_set : nat.setUint64.spec (GF := GF) (hG := hG))
    (wp_get : getStack.spec (GF := GF) (hG := hG))
    (wp_free : stack.free.spec (GF := GF) (hG := hG))
    (wp_mul : magnitudeMul (GF := GF) (hG := hG)) :
    magnitudeRange (GF := GF) (hG := hG) := by
  intro p n z zs a b
  exact wp_magnitudeRangeAt wp_set wp_get wp_free wp_mul p n z zs a b

theorem wp_int_rangeAt
    (wp_set : Int.SetInt64.spec (GF := GF) (hG := hG))
    (p : Loc) (z : Int) (a b : w64)
    (wp_range : ∀ (s : GoSlice) (ws : List w64) (lo hi : w64),
      rangeProduct (uint.Z lo) (uint.Z hi) = ((rangeProduct (sint.Z a) (sint.Z b)).natAbs : Int) →
      magnitudeRangeAt (GF := GF) (hG := hG) null (W64 0) s ws lo hi) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ ownInt p z }}
      (App (App (Val (p @!! go.GoType.PointerType Int'.ty @!! go!"MulRange")) (Val #a)) (Val #b))
    {{ RET #p; ownInt p (rangeProduct (sint.Z a) (sint.Z b)) }} := by
  wp_start as Hp
  wp_auto
  by_cases hab : sint.Z b < sint.Z a
  · rw [decide_eq_true hab]
    wp_auto
    wp_apply wp_set p z (W64 1) $$ Hp as Hp
    iapply HΦ
    rw [rangeProduct_empty _ _ hab, show sint.Z (W64 1) = 1 from rfl]
    iexact Hp
  rw [decide_eq_false hab]
  wp_auto
  by_cases ha : sint.Z a ≤ 0
  · rw [decide_eq_true (show sint.Z a ≤ sint.Z (W64 0) by word)]
    wp_auto
    by_cases hb : 0 ≤ sint.Z b
    · rw [decide_eq_true (show sint.Z (W64 0) ≤ sint.Z b by word)]
      wp_auto
      wp_apply wp_set p z (W64 0) $$ Hp as Hp
      iapply HΦ
      rw [rangeProduct_zero _ _ ha hb, show sint.Z (W64 0) = 0 from rfl]
      iexact Hp
    rw [decide_eq_false (show ¬ sint.Z (W64 0) ≤ sint.Z b by word)]
    wp_auto
    rw [decide_eq_true (show sint.Z a < sint.Z (W64 0) by word)]
    unfold ownInt
    icases Hp with ⟨%c, %ws, Hp, Hw, Hc, -⟩
    wp_auto
    wp_method_call
    wp_auto
    have h := wp_range c.abs' ws (-b) (-a) (by
      rw [show uint.Z (-b) = -sint.Z b by word,show uint.Z (-a) = -sint.Z a by word,
        rangeProduct_neg (sint.Z a) (sint.Z b) (by omega)]
      have := rangeProduct_pos (-sint.Z b) (-sint.Z a) (by omega)
      split <;> omega)
    simp only [magnitudeRangeAt, optionalStack, ↓reduceIte] at h
    wp_apply h $$ [$Hw $Hc] as %r ⟨%rs, -, Hr, Hrc, %hr⟩
    iapply HΦ
    iexists _, rs
    iframe
    ipureintro
    rw [show uint.Z (-b) = -sint.Z b by word, show uint.Z (-a) = -sint.Z a by word] at hr
    refine ⟨?_, hr.1, ?_⟩
    · simp only [decide_eq_true_eq, range_even a b (by omega) (by omega), hr.2]
      exact rangeProduct_neg _ _ (by omega)
    intro he
    have hpos := rangeProduct_pos (-sint.Z b) (-sint.Z a) (by omega)
    rw [he, natValue] at hr
    omega
  rw [decide_eq_false (show ¬ sint.Z a ≤ sint.Z (W64 0) by word)]
  wp_auto
  rw [decide_eq_false (show ¬ sint.Z a < sint.Z (W64 0) by word)]
  unfold ownInt
  icases Hp with ⟨%c, %ws, Hp, Hw, Hc, -⟩
  wp_auto
  wp_method_call
  wp_auto
  have h := wp_range c.abs' ws a b (by
    rw [show uint.Z a = sint.Z a by word,show uint.Z b = sint.Z b by word]
    have := rangeProduct_pos (sint.Z a) (sint.Z b) (by omega)
    omega)
  simp only [magnitudeRangeAt, optionalStack, ↓reduceIte] at h
  wp_apply h $$ [$Hw $Hc] as %r ⟨%rs, -, Hr, Hrc, %hr⟩
  iapply HΦ
  iexists _, rs
  iframe
  ipureintro
  rw [show uint.Z a = sint.Z a by word, show uint.Z b = sint.Z b by word] at hr
  exact ⟨hr.2.symm, hr.1, fun _ => rfl⟩

theorem wp_int_range
    (wp_set : Int.SetInt64.spec (GF := GF) (hG := hG))
    (wp_range : magnitudeRange (GF := GF) (hG := hG))
    (p : Loc) (z : Int) (a b : w64) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ ownInt p z }}
      (App (App (Val (p @!! go.GoType.PointerType Int'.ty @!! go!"MulRange")) (Val #a)) (Val #b))
    {{ RET #p; ownInt p (rangeProduct (sint.Z a) (sint.Z b)) }} :=
  wp_int_rangeAt wp_set p z a b (fun s ws lo hi _ => wp_range null (W64 0) s ws lo hi)

end Perennial.math.big
