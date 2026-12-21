/- Even-modulus exponentiation by recursion on strictly smaller moduli. -/
module

public import Perennial.Proof.math.big.PowerFactors
public import Perennial.Proof.math.big.BinaryStep
public import Perennial.Spec.math.big.nat__trailingZeroBits
public import Perennial.Spec.math.big.nat__lsh
public import Perennial.Spec.math.big.nat__rsh
public import Perennial.Spec.math.big.nat__subMod2N
public import Perennial.Spec.math.big.nat__trunc

@[expose] public section

noncomputable section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- A nonempty aliased receiver is discarded before either operand is read. -/
def powerBuffer (s x y : GoSlice) (ws : List w64) : IProp GF :=
  iprop((s ↦* ws ∗ ownSliceCap w64 s (DFrac.own 1)) ∨
    ⌜(s = x ∨ s = y) ∧ 0 < sint.Z s.cap⌝)

abbrev magnitudePower (limit : Nat) : Prop :=
  ∀ (p : Loc) (sn : w64) (s x y m : GoSlice) (ws xs ys ms : List w64) (dx dy dm : DFrac)
    (slow : Bool), natNormalized xs → natNormalized ys → natNormalized ms →
    (natValue ms).toNat < limit →
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ optionalStack p sn ∗
       powerBuffer s x y ws ∗ x ↦*{dx} xs ∗ ownSliceCap w64 x dx ∗
       y ↦*{dy} ys ∗ ownSliceCap w64 y dy ∗ m ↦*{dm} ms }}
      (App (App (App (App (App (Val (s @!! nat.ty @!! go!"expNN")) (Val #p)) (Val #x))
        (Val #y)) (Val #m)) (Val #slow))
    {{ (r : GoSlice), RET #r; ∃ rs : List w64, optionalStack p sn ∗
       r ↦* rs ∗ ownSliceCap w64 r (DFrac.own 1) ∗ x ↦*{dx} xs ∗ ownSliceCap w64 x dx ∗
       y ↦*{dy} ys ∗ ownSliceCap w64 y dy ∗ m ↦*{dm} ms ∗
       ⌜natNormalized rs ∧ natValue rs = natValue xs ^ (natValue ys).toNat % natValue ms⌝ }}

abbrev magnitudePowerBelow (P : Int → Prop) (limit : Nat) : Prop :=
  ∀ (p : Loc) (sn : w64) (s x y m : GoSlice) (ws xs ys ms : List w64) (dx dy dm : DFrac)
    (slow : Bool), natNormalized xs → natNormalized ys → natNormalized ms →
    (natValue ms).toNat < limit → BinaryBound P (natValue xs) (natValue ms) (natValue ys).toNat →
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ optionalStack p sn ∗
       powerBuffer s x y ws ∗ x ↦*{dx} xs ∗ ownSliceCap w64 x dx ∗
       y ↦*{dy} ys ∗ ownSliceCap w64 y dy ∗ m ↦*{dm} ms }}
      (App (App (App (App (App (Val (s @!! nat.ty @!! go!"expNN")) (Val #p)) (Val #x))
        (Val #y)) (Val #m)) (Val #slow))
    {{ (r : GoSlice), RET #r; ∃ rs : List w64, optionalStack p sn ∗
       r ↦* rs ∗ ownSliceCap w64 r (DFrac.own 1) ∗ x ↦*{dx} xs ∗ ownSliceCap w64 x dx ∗
       y ↦*{dy} ys ∗ ownSliceCap w64 y dy ∗ m ↦*{dm} ms ∗
       ⌜natNormalized rs ∧ natValue rs = natValue xs ^ (natValue ys).toNat % natValue ms⌝ }}

variable [package_sem : math.big.Assumptions]

set_option maxHeartbeats 2000000 in
theorem wp_evenPowerFor {P : Int → Prop}
    (down : ∀ x y, x ≤ y → P y → P x)
    (inverse : magnitudeInverseFor (GF := GF) (hG := hG) P)
    (mul : binaryMul (GF := GF) (hG := hG) P)
    (tz : nat.trailingZeroBits.spec (GF := GF) (hG := hG))
    (lsh : nat.lsh.spec (GF := GF) (hG := hG))
    (rsh : nat.rsh.spec (GF := GF) (hG := hG))
    (set : nat.set.spec (GF := GF) (hG := hG))
    (sub : nat.subMod2N.spec (GF := GF) (hG := hG))
    (trunc : nat.trunc.spec (GF := GF) (hG := hG))
    (add : nat.add.spec (GF := GF) (hG := hG))
    (p : Loc) (sn : w64) (s x y m : GoSlice) (ws xs ys ms : List w64) (dx dy dm : DFrac)
    (nx : natNormalized xs) (ny : natNormalized ys) (nm : natNormalized ms)
    (hm : 0 < natValue ms) (even : natValue ms % 2 = 0)
    (notpow : natValue ms ≠ 2^(natValue ms).trailingZeros)
    (sx : P (natValue xs)) (sm : P (natValue ms))
    (power : magnitudePowerBelow (GF := GF) (hG := hG) P (natValue ms).toNat) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ optionalStack p sn ∗
       s ↦* ws ∗ ownSliceCap w64 s (DFrac.own 1) ∗ x ↦*{dx} xs ∗ ownSliceCap w64 x dx ∗
       y ↦*{dy} ys ∗ ownSliceCap w64 y dy ∗ m ↦*{dm} ms }}
      (App (App (App (App (Val (s @!! nat.ty @!! go!"expNNMontgomeryEven")) (Val #p)) (Val #x))
        (Val #y)) (Val #m))
    {{ (r : GoSlice), RET #r; ∃ rs : List w64, optionalStack p sn ∗
       r ↦* rs ∗ ownSliceCap w64 r (DFrac.own 1) ∗ x ↦*{dx} xs ∗ ownSliceCap w64 x dx ∗
       y ↦*{dy} ys ∗ ownSliceCap w64 y dy ∗ m ↦*{dm} ms ∗
       ⌜natNormalized rs ∧ natValue rs = natValue xs ^ (natValue ys).toNat % natValue ms⌝ }} := by
  wp_start as ⟨Hp, Hs, Hsc, Hx, Hxc, Hy, Hyc, Hm⟩
  ihave %len := words_bound _ _ _ $$ Hm
  ihave %lm := ownSlice_len $$ Hm
  unfold maxAddr at len
  icases natOne_of_init $$ Hpkg with ⟨%one, #Hone, #Hwords⟩
  wp_auto
  wp_method_call
  wp_auto
  wp_apply tz m ms dm nm $$ [$Hm] as %n ⟨Hm, %hn⟩
  have ht : n.toNat = (natValue ms).trailingZeros := by unfold uint.Z at hn; omega
  obtain ⟨hn', split, hb, odd⟩ := power_factors _ hm even notpow _ ht
  have ha : 1 < (2 : Int)^n.toNat := by
    exact_mod_cast Nat.one_lt_pow (by omega : n.toNat ≠ 0) (by decide : 1 < 2)
  have la : 2^n.toNat < natValue ms := by
    have := Int.mul_lt_mul_of_pos_left hb (by omega : 0 < (2 : Int)^n.toNat)
    rw [Int.mul_one, ← split] at this; exact this
  have lb : natValue ms / 2^n.toNat < natValue ms := by
    have := Int.mul_lt_mul_of_pos_right ha (by omega : 0 < natValue ms / 2^n.toNat)
    rw [Int.one_mul, ← split] at this; exact this
  have bound : n.toNat + 63 < 2^64 := by
    have lt := natValue_lt_radix ms
    change natValue ms < ((2 : Int)^64)^ms.length at lt
    rw [← Int.pow_mul] at lt
    have hnlt : n.toNat < 64 * ms.length := by
      apply Nat.lt_of_not_ge; intro h
      have le : (2 : Int)^(64*ms.length) ≤ 2^n.toNat := by
        exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) h
      omega
    word
  have left := lsh slice.nil one [] [W64 1] (some DFrac.discard) n (by simp [sameInput])
    (by simp [natNormalized])
  simp only [operand] at left
  wp_apply left $$ [] as %m1 ⟨%as1, H1, H1c, -, -, %n1, %v1⟩
  · iframe Hwords
    isplitr
    · iapply ownSlice_nil
    iapply ownSliceCap_nil
  rw [show natValue [W64 1] = 1 by rfl, Int.one_mul] at v1
  have right := rsh slice.nil m [] ms (some dm) n (by simp [sameInput]) nm
  simp only [operand] at right
  wp_apply right $$ [Hm] as %m2 ⟨%bs, H2, H2c, -, Hm, %n2, %v2⟩
  · iframe Hm
    isplitr
    · iapply ownSlice_nil
    iapply ownSliceCap_nil


  have sa := down (natValue as1) _ (by omega) sm
  have sb := down (natValue bs) _ (by omega) sm
  wp_apply power p sn slice.nil x y m1 [] xs ys as1 dx dy (DFrac.own 1) false nx ny n1
    (by omega) ⟨sx,sa,by intro; omega⟩ $$ [Hp Hx Hxc Hy Hyc H1] as %z1 ⟨%us, Hp, Hu, Huc, Hx, Hxc, Hy, Hyc, H1, %nu, %vu⟩
  · iframe
    unfold powerBuffer; ileft
    isplitr
    · iapply ownSlice_nil
    iapply ownSliceCap_nil
  wp_apply power p sn slice.nil x y m2 [] xs ys bs dx dy (DFrac.own 1) false nx ny n2
    (by omega) ⟨sx,sb,by intro; omega⟩ $$ [Hp Hx Hxc Hy Hyc H2] as %z2 ⟨%vs, Hp, Hv, Hvc, Hx, Hxc, Hy, Hyc, H2, %nv, %vv⟩
  · iframe
    unfold powerBuffer; ileft
    isplitr
    · iapply ownSlice_nil
    iapply ownSliceCap_nil
  wp_method_call
  wp_auto
  have copy := set s ws z2 vs (some (DFrac.own 1)) (by simp [sameInput]) s rfl rfl
  simp only [operand] at copy
  wp_apply copy $$ [$Hs $Hsc $Hv] as %z ⟨Hz, Hzc, -, Hv⟩
  wp_method_call
  wp_auto
  rw [v1] at vu
  wp_apply sub z1 z2 us vs n nu nv bound (by rw [vu]; apply Int.emod_lt_of_pos; omega)
    $$ [$Hu $Huc $Hv $Hvc] as %delta ⟨%ds, Hd, Hdc, Hv, Hvc, %nd, %vd⟩
  have cop : Int.gcd (natValue bs) (natValue as1) = 1 := by
    rw [v1, v2]; exact odd_coprime_pow _ odd _
  wp_apply inverse slice.nil m2 m1 [] bs as1 (by simp [natNormalized])
    n2 n1 (by omega) (by omega) cop sa $$ [H2 H2c H1 H1c]
    as %inv ⟨%is', H2, H2c, Hi, Hic, %ni, %li, %vi⟩
  · iframe
    isplitr
    · iapply ownSlice_nil
    iapply ownSliceCap_nil
  wp_method_call
  wp_auto
  have mul1 := mul p sn z2 delta inv vs ds is' (some (DFrac.own 1)) (some (DFrac.own 1))
    (by simp [sameInput]) (by simp [sameInput]) ni (down _ _ (Int.le_of_lt li) sa)
  simp only [magnitudeMulAt, productOperand] at mul1
  wp_apply mul1 $$ [$Hp $Hv $Hvc $Hd $Hdc $Hi $Hic]
    as %v ⟨%vs', Hp, Hv, Hvc, ⟨Hd, Hdc⟩, -, %nv', %vv'⟩
  wp_method_call
  wp_auto
  have cut := trunc v v vs' vs' none n (by simp [sameInput]) (fun _ => nv') bound
  simp only [operand] at cut
  wp_apply cut $$ [$Hv $Hvc] as %k ⟨%ks, Hk, Hkc, -, -, %nk, %vk⟩
  wp_method_call
  wp_auto
  have mul2 := mul p sn delta k m2 ds ks bs (some (DFrac.own 1)) (some (DFrac.own 1))
    (by simp [sameInput]) (by simp [sameInput]) n2 sb
  simp only [magnitudeMulAt, productOperand] at mul2
  wp_apply mul2 $$ [$Hp $Hd $Hdc $Hk $Hkc $H2 $H2c]
    as %q ⟨%qs, Hp, Hq, -, -, -, %nq, %vq⟩
  wp_method_call
  wp_auto
  have sum := add z z q vs vs qs none (some (DFrac.own 1)) (by simp [sameInput])
    (by simp [sameInput]) nv nq z rfl rfl
  simp only [operand] at sum
  wp_apply sum $$ [$Hz $Hzc $Hq] as %r ⟨%rs, Hr, Hrc, -, -, -, %nr, %vr⟩
  iapply HΦ; iexists rs; iframe
  ipureintro; refine ⟨nr, ?_⟩
  rw [v1] at vi
  have fac : natValue ms = 2^n.toNat * natValue bs := by rw [v2]; exact split
  rw [vr, vq, vk, vv', vd, vu, vv, fac]
  exact chinese_remainder _ _ _ _ (by omega) (by omega) vi

theorem wp_evenPower
    (inverse : signedInverse (GF := GF) (hG := hG))
    (mul : magnitudeMul (GF := GF) (hG := hG))
    (tz : nat.trailingZeroBits.spec (GF := GF) (hG := hG))
    (lsh : nat.lsh.spec (GF := GF) (hG := hG))
    (rsh : nat.rsh.spec (GF := GF) (hG := hG))
    (set : nat.set.spec (GF := GF) (hG := hG))
    (sub : nat.subMod2N.spec (GF := GF) (hG := hG))
    (trunc : nat.trunc.spec (GF := GF) (hG := hG))
    (add : nat.add.spec (GF := GF) (hG := hG))
    (p : Loc) (sn : w64) (s x y m : GoSlice) (ws xs ys ms : List w64) (dx dy dm : DFrac)
    (nx : natNormalized xs) (ny : natNormalized ys) (nm : natNormalized ms)
    (hm : 0 < natValue ms) (even : natValue ms % 2 = 0)
    (notpow : natValue ms ≠ 2^(natValue ms).trailingZeros)
    (power : magnitudePower (GF := GF) (hG := hG) (natValue ms).toNat) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ optionalStack p sn ∗
       s ↦* ws ∗ ownSliceCap w64 s (DFrac.own 1) ∗ x ↦*{dx} xs ∗ ownSliceCap w64 x dx ∗
       y ↦*{dy} ys ∗ ownSliceCap w64 y dy ∗ m ↦*{dm} ms }}
      (App (App (App (App (Val (s @!! nat.ty @!! go!"expNNMontgomeryEven")) (Val #p)) (Val #x))
        (Val #y)) (Val #m))
    {{ (r : GoSlice), RET #r; ∃ rs : List w64, optionalStack p sn ∗
       r ↦* rs ∗ ownSliceCap w64 r (DFrac.own 1) ∗ x ↦*{dx} xs ∗ ownSliceCap w64 x dx ∗
       y ↦*{dy} ys ∗ ownSliceCap w64 y dy ∗ m ↦*{dm} ms ∗
       ⌜natNormalized rs ∧ natValue rs = natValue xs ^ (natValue ys).toNat % natValue ms⌝ }} :=
  wp_evenPowerFor (P := fun _ => True) (by simp)
    (fun s g n ws gs ns nw ng nn hg hn hcop _ => wp_magnitudeInverse inverse s g n ws gs ns nw ng nn hg hn hcop)
    (fun p n z a b zs as' bs da db ha hb _ _ => mul p n z a b zs as' bs da db ha hb)
    tz lsh rsh set sub trunc add p sn s x y m ws xs ys ms dx dy dm nx ny nm hm even notpow
    trivial trivial (fun p sn s x y m ws xs ys ms dx dy dm slow nx ny nm lt _ =>
      power p sn s x y m ws xs ys ms dx dy dm slow nx ny nm lt)

end Perennial.math.big
