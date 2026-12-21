/- The deterministic filters and two probable-prime tests in Int.ProbablyPrime. -/
module

public import Perennial.Proof.math.big.MillerRabin
public import Perennial.Proof.math.big.LucasTest
public import Perennial.Spec.math.big.nat__modW

@[expose] public section

noncomputable section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

def smallPrime (n : Int) : Bool :=
  [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61].contains n

def smallFactor (n : Int) : Bool :=
  [3,5,7,11,13,17,19,23,37,29,31,41,43,47,53].any fun p => decide (n % p = 0)

def probableResult (n : Int) (count : Nat) (b : Bool) : Prop :=
  if n < 64 then b = smallPrime n
  else if n % 2 = 0 ∨ smallFactor n = true then b = false
  else ∃ mr, millerResult n true count mr ∧ (if mr then lucasResult n b else b = false)

def probableSafe (n : Int) : Prop :=
  64 ≤ n → n % 2 = 1 → smallFactor n = false → lucasSearchBound n

theorem probableSafe.small {n : Int} (h : n ≤ 10002) : probableSafe n := by
  intro lo _ _
  exact ⟨n-2,by omega,by omega,Or.inl (by rw [lucas_stop (by omega)]; decide)⟩

theorem probableResult.accept {n : Int} {b : Bool} {count : Nat}
    (h : probableResult n count b) (hp : OddPrime n) : b = true := by
  have large := hp.large
  have odd := hp.odd
  have test (d : Int) (lo : 1 < d) (dvd : n % d = 0) : d = n :=
    (hp.prime d (by omega) (Int.dvd_of_emod_eq_zero dvd)).resolve_left (by omega)
  unfold probableResult at h
  split at h
  · rw [h]
    have check : ∀ i : Fin 64, 1 < i.val → i.val % 2 = 1 →
        (i.val % 3 ≠ 0 ∨ i.val = 3) → (i.val % 5 ≠ 0 ∨ i.val = 5) →
        (i.val % 7 ≠ 0 ∨ i.val = 7) → smallPrime i.val = true := by decide
    have h3 := test 3 (by decide)
    have h5 := test 5 (by decide)
    have h7 := test 7 (by decide)
    have e := check ⟨n.toNat, by omega⟩ (by simp; omega) (by simp; omega)
      (by simp; omega) (by simp; omega) (by simp; omega)
    simpa [Int.toNat_of_nonneg (by omega : 0 ≤ n)] using e
  · have clear : smallFactor n ≠ true := by
      intro hit
      obtain ⟨d,mem,dvd⟩ := List.any_eq_true.mp hit
      simp at mem
      have := test d (by omega) (of_decide_eq_true dvd)
      omega
    rw [ite_eq_right (not_or.mpr ⟨by omega,clear⟩)] at h
    obtain ⟨mr,m,r⟩ := h
    rw [m.accept hp,ite_eq_left rfl] at r
    exact r.accept hp (by omega)

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : math.big.Assumptions]

abbrev probableFor (P : Int → Prop) : Prop :=
  ∀ (p : Loc) (x : Int) (reps : w64), 0 ≤ sint.Z reps → probableSafe x → P x →
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ ownInt p x }}
      (App (Val (p @!! go.GoType.PointerType Int'.ty @!! go!"ProbablyPrime")) (Val #reps))
    {{ (b : Bool), RET #b; ownInt p x ∗ ⌜probableResult x (sint.nat (reps+W64 1)) b⌝ }}

set_option maxHeartbeats 7000000 in
set_option maxRecDepth 8192 in
theorem wp_probablyPrimeFor {P : Int → Prop}
    (lucas : lucasFor (GF := GF) (hG := hG) P)
    (miller : millerRabinFor (GF := GF) (hG := hG) P)
    (rem : nat.modW.spec (GF := GF) (hG := hG))
    (get : getStack.spec (GF := GF) (hG := hG))
    (free : stack.free.spec (GF := GF) (hG := hG)) :
    probableFor (GF := GF) (hG := hG) P := fun p x reps valid safe size => by
  wp_start as H
  iunfold ownInt at H
  icases H with ⟨%v,%ws,Hp,Hw,Hc,%hx,%nw,%nz⟩
  ihave %lw := ownSlice_len $$ Hw
  wp_auto
  wp_apply wp_with_defer as %defer Hdefer
  rw [decide_eq_false (show ¬sint.Z reps < sint.Z (W64 0) by word)]
  wp_auto
  have nonpos (h : x ≤ 0) : probableResult x (sint.nat (reps+W64 1)) false := by
    rw [probableResult,ite_eq_left (by omega)]
    simp [smallPrime]; omega
  by_cases neg : v.neg' = true
  · rw [neg]; wp_auto
    iapply HΦ
    isplitl [Hp Hw Hc]
    · unfold ownInt; iexists v,ws; iframe; ipureintro; exact ⟨hx,nw,nz⟩
    ipureintro; apply nonpos
    rw [hx,ite_eq_left neg]; have := natValue_nonneg ws; omega
  rw [show v.neg' = false from Bool.eq_false_iff.mpr neg]
  wp_auto
  have val : x = natValue ws := by rwa [ite_eq_right neg] at hx
  by_cases empty : v.abs'.len = W64 0
  · rw [decide_eq_true empty]; wp_auto
    iapply HΦ
    isplitl [Hp Hw Hc]
    · unfold ownInt; iexists v,ws; iframe; ipureintro; exact ⟨hx,nw,nz⟩
    ipureintro; apply nonpos
    rw [val,List.eq_nil_of_length_eq_zero (by word : ws.length = 0),natValue]
    exact Int.le_refl _
  rw [decide_eq_false empty]
  wp_auto
  have ne : ws ≠ [] := by intro e; rw [e] at lw; simp at lw; word
  obtain ⟨d,ds,rfl⟩ := List.exists_cons_of_ne_nil ne
  simp only [List.length_cons] at lw
  rw [ite_eq_left (by word)]
  wp_apply wp_load_slice_index v.abs' (sint.Z (W64 0)) (d::ds) (DFrac.own 1) d (by word)
    $$ [Hw] as Hw
  · iframe; ipureintro; rfl
  have one : v.abs'.len = W64 1 ↔ x < 2^64 := by
    rw [val,natValue_lt_word _ nw,List.length_cons]; word
  have digit (h : x < 2^64) : x = uint.Z d := by
    have e := (natValue_lt_word _ nw).mp (val ▸ h)
    simp at e
    rw [val,e,natValue,natValue,Int.mul_zero,Int.add_zero]
  wp_bind (If _ _ (Val #false))
  iapply (wp_wand (Φ := fun ret => iprop(⌜ret = #(decide (x < 64))⌝ ∗ w_ptr ↦ d))) $$ [w]
  · wp_if_destruct
    · iframe; ipureintro; rw [digit (one.mp Hif)]; rfl
    rw [decide_eq_false (show ¬x < 64 by have := mt one.mpr Hif; omega)]
    iframe; ipureintro; rfl
  iintro %ret ⟨%he,w⟩; subst ret; wp_auto
  wp_if_destruct
  · iapply HΦ
    isplitl [Hp Hw Hc]
    · unfold ownInt; iexists v,(d::ds); iframe; ipureintro; exact ⟨hx,nw,nz⟩
    ipureintro
    rw [probableResult,ite_eq_left Hif,digit (by omega)]
    have mask : ∀ i : Fin 64, (!decide (W64 2891462833508853932 &&& W64 1 <<< W64 i.val = W64 0)) =
        smallPrime (uint.Z (W64 i.val)) := by decide
    have eq := digit (by omega)
    have test := mask ⟨d.toNat,by word⟩
    simpa only [show W64 (↑d.toNat) = d by word] using test
  have large : 64 ≤ x := by omega
  have parity : x%2 = uint.Z (d &&& W64 1) := by rw [val,low_word_mod_two]
  wp_if_destruct
  · iapply HΦ
    isplitl [Hp Hw Hc]
    · unfold ownInt; iexists v,(d::ds); iframe; ipureintro; exact ⟨hx,nw,nz⟩
    ipureintro
    rw [probableResult,ite_eq_right (by omega),ite_eq_left (Or.inl (by word))]
  have odd : x%2 = 1 := by word
  wp_method_call
  wp_auto
  wp_apply rem v.abs' (d::ds) (DFrac.own 1) (W64 16294579238595022365) (by decide)
    $$ [$Hw] as %r ⟨Hw,%hr⟩
  rw [← val] at hr
  have filter (m k : Int) (hm : 0 < m) (mb : m < 2^32)
      (hk : 0 < k) (kb : k < 2^32) (dm : m ∣ 16294579238595022365) (dk : k ∣ m) :
      (W32 (uint.Z (r % W64 m)) % W32 k = W32 0) ↔ x%k = 0 := by
    change uint.Z r = x%16294579238595022365 at hr
    have e : uint.Z (r % W64 m) = x % m := by
      rw [← Int.emod_emod_of_dvd x dm,← hr]
      have h : uint.Z (W64 m) = m := by word
      conv => rhs; arg 2; rw [← h]
      simp only [uint.Z,BitVec.toNat_umod,Int.natCast_emod]
    have em := Int.emod_lt_of_pos x hm
    have ep := Int.emod_nonneg x (by omega : m ≠ 0)
    rw [e,← Int.emod_emod_of_dvd x dk]
    have a : uint.Z (W32 (x%m)) = x%m := by word
    have b : uint.Z (W32 k) = k := by word
    have eq : uint.Z (W32 (x%m) % W32 k) = x%m%k := by
      conv => rhs; rw [← a,← b]
      simp only [uint.Z,BitVec.toNat_umod,Int.natCast_emod]
    rw [← eq]; word
  wp_bind (If _ (Val #true) _)
  iapply (wp_wand (Φ := fun ret => iprop(⌜ret = #(smallFactor x)⌝))) $$ [rA rB]
  · have A := fun k hk kb => filter 4127218095 k (by decide) (by decide) hk kb (by decide)
    have B := fun k hk kb => filter 3948078067 k (by decide) (by decide) hk kb (by decide)
    have f3 := A 3 (by decide) (by decide) (by decide)
    have f5 := A 5 (by decide) (by decide) (by decide)
    have f7 := A 7 (by decide) (by decide) (by decide)
    have f11 := A 11 (by decide) (by decide) (by decide)
    have f13 := A 13 (by decide) (by decide) (by decide)
    have f17 := A 17 (by decide) (by decide) (by decide)
    have f19 := A 19 (by decide) (by decide) (by decide)
    have f23 := A 23 (by decide) (by decide) (by decide)
    have f37 := A 37 (by decide) (by decide) (by decide)
    have f29 := B 29 (by decide) (by decide) (by decide)
    have f31 := B 31 (by decide) (by decide) (by decide)
    have f41 := B 41 (by decide) (by decide) (by decide)
    have f43 := B 43 (by decide) (by decide) (by decide)
    have f47 := B 47 (by decide) (by decide) (by decide)
    have f53 := B 53 (by decide) (by decide) (by decide)
    repeat' wp_if_destruct
    all_goals
      ipureintro
      simp only [f3,f5,f7,f11,f13,f17,f19,f23,f37,f29,f31,f41,f43,f47,f53] at *
      simp_all [smallFactor]
  iintro %ret %he
  subst ret; wp_auto
  by_cases factor : smallFactor x = true
  · rw [factor]; wp_auto
    iapply HΦ
    isplitl [Hp Hw Hc]
    · unfold ownInt; iexists v,(d::ds); iframe; ipureintro; exact ⟨hx,nw,nz⟩
    ipureintro
    rw [probableResult,ite_eq_right (by omega),ite_eq_left (Or.inr factor)]
  have clean := Bool.eq_false_iff.mpr factor
  rw [clean]
  wp_auto
  wp_apply get as %stk Hstk
  rw [method_unfold (t := go.GoType.PointerType nat.ty)]
  try iPkgInit
  wp_auto
  wp_apply miller stk (W64 0) v.abs' (d::ds) (DFrac.own 1) (reps+W64 1) true nw
    (by omega) (by omega) (val ▸ size) $$ [$Hstk $Hw] as %mr ⟨Hstk,Hw,%pass⟩
  rw [← val] at pass
  cases mr
  · wp_auto
    wp_apply free stk (W64 0) $$ [$Hstk]
    iapply HΦ
    isplitl [Hp Hw Hc]
    · unfold ownInt; iexists v,(d::ds); iframe; ipureintro; exact ⟨hx,nw,nz⟩
    ipureintro
    rw [probableResult,ite_eq_right (by omega),ite_eq_right (by simp [clean,odd])]
    exact ⟨false,pass,rfl⟩
  wp_auto
  rw [method_unfold (t := go.GoType.PointerType nat.ty)]
  try iPkgInit
  wp_auto
  have three : x%3 ≠ 0 := by
    intro e
    simp [smallFactor,e] at clean
  wp_apply lucas stk (W64 0) v.abs' (d::ds) nw (by omega) (by omega)
    (val ▸ (show lucasSafe x from ⟨safe large odd clean,three⟩)) (val ▸ size) $$ [$Hstk $Hw $Hc] as %b ⟨Hstk,Hw,Hc,%test⟩
  wp_apply free stk (W64 0) $$ [$Hstk]
  iapply HΦ
  isplitl [Hp Hw Hc]
  · unfold ownInt; iexists v,(d::ds); iframe; ipureintro; exact ⟨hx,nw,nz⟩
  ipureintro
  rw [probableResult,ite_eq_right (by omega),ite_eq_right (by simp [clean,odd])]
  rw [← val] at test
  exact ⟨true,pass,test⟩

theorem wp_probablyPrime
    (lucas : ∀ (p : Loc) (sn : w64) (n : GoSlice) (ns : List w64)
    (_nn : natNormalized ns) (_large : 5 ≤ natValue ns) (_odd : natValue ns % 2 = 1)
    (_safe : lucasSafe (natValue ns)),
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ ownStack p sn ∗ n ↦* ns ∗
        ownSliceCap w64 n (DFrac.own 1) }}
      (App (Val (n @!! nat.ty @!! go!"probablyPrimeLucas")) (Val #p))
    {{ (result : Bool), RET #result; ownStack p sn ∗ n ↦* ns ∗
      ownSliceCap w64 n (DFrac.own 1) ∗ ⌜lucasResult (natValue ns) result⌝ }})
    (miller : ∀ (p : Loc) (sn : w64) (n : GoSlice) (ns : List w64) (dn : DFrac) (reps : w64) (force : Bool)
    (_nn : natNormalized ns) (_large : 3 < natValue ns) (_odd : natValue ns % 2 = 1),
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ ownStack p sn ∗ n ↦*{dn} ns }}
      (App (App (App (Val (n @!! nat.ty @!! go!"probablyPrimeMillerRabin")) (Val #p))
        (Val #reps)) (Val #force))
    {{ (result : Bool), RET #result; ownStack p sn ∗ n ↦*{dn} ns ∗
      ⌜millerResult (natValue ns) force (sint.nat reps) result⌝ }})
    (rem : nat.modW.spec (GF := GF) (hG := hG))
    (get : getStack.spec (GF := GF) (hG := hG))
    (free : stack.free.spec (GF := GF) (hG := hG))
    (p : Loc) (x : Int) (reps : w64) (valid : 0 ≤ sint.Z reps) (safe : probableSafe x) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ ownInt p x }}
      (App (Val (p @!! go.GoType.PointerType Int'.ty @!! go!"ProbablyPrime")) (Val #reps))
    {{ (b : Bool), RET #b; ownInt p x ∗ ⌜probableResult x (sint.nat (reps+W64 1)) b⌝ }} :=
  wp_probablyPrimeFor (P := fun _ => True)
    (fun p sn n ns nn large odd safe _ => lucas p sn n ns nn large odd safe)
    (fun p sn n ns dn reps force nn large odd _ => miller p sn n ns dn reps force nn large odd)
    rem get free p x reps valid safe trivial

end Perennial.math.big
