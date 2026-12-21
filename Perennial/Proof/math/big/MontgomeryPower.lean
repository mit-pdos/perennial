/- Odd-modulus exponentiation with four-bit windows. -/
module

public import Perennial.Proof.math.big.DivisionAlias
public import Perennial.Proof.math.big.TruncatedDivision
public import Perennial.Proof.math.big.MontgomeryInverse
public import Perennial.Proof.math.big.Truncation
public import Perennial.Proof.math.big.PowerTable
public import Perennial.Proof.math.big.ExponentWindow
public import Perennial.Proof.math.big.Make
public import Perennial.Proof.math.big.Normalize
public import Perennial.Proof.math.big.Compare
public import Perennial.Proof.math.big.BitUpdate
public import Perennial.Spec.math.big.nat__montgomery
public import Perennial.Spec.math.big.nat__lsh
public import Perennial.Spec.math.big.nat__sub

@[expose] public section

noncomputable section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

theorem pow_congr_mod {x y m : Int} (h : x % m = y % m) (e : Nat) :
    x^e % m = y^e % m := by
  induction e with
  | zero => simp
  | succ e ih => rw [Int.pow_succ, Int.pow_succ, Int.mul_emod, ih, h, ← Int.mul_emod]

theorem normalized_equal (xs ys : List w64) (hy : natNormalized ys)
    (hl : xs.length = ys.length) (he : natValue xs = natValue ys) : natNormalized xs := by
  rcases List.eq_nil_or_concat xs with h | ⟨l, w, h⟩
  · simp [h, natNormalized]
  rw [List.concat_eq_append] at h
  subst xs
  have lt : l.length < ys.length := by simp at hl; omega
  have hv := natValue_lt_of_length_lt l ys hy lt
  rw [natValue_snoc] at he
  have hw : w ≠ 0#64 := by
    intro e
    rw [e, show uint.Z (0#64) = 0 from rfl, Int.mul_zero, Int.add_zero] at he
    omega
  simp [natNormalized, hw]

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

theorem wp_reduce {P : Int → Prop} (div : magnitudeDivFor (GF := GF) (hG := hG) P)
    (p : Loc) (sn : w64) (t x m : GoSlice) (ts xs ms : List w64) (dx dm : DFrac)
    (nx : natNormalized xs) (nm : natNormalized ms) (hne : ms ≠ []) (size : P (natValue ms)) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ optionalStack p sn ∗
        t ↦* ts ∗ ownSliceCap w64 t (DFrac.own 1) ∗ x ↦*{dx} xs ∗ m ↦*{dm} ms }}
      (App (App (App (App (Val (slice.nil @!! nat.ty @!! go!"div")) (Val #p)) (Val #t))
        (Val #x)) (Val #m))
    {{ (q r : GoSlice), RET (PairV #q #r); ∃ rs : List w64, optionalStack p sn ∗
        x ↦*{dx} xs ∗ m ↦*{dm} ms ∗ r ↦* rs ∗ ownSliceCap w64 r (DFrac.own 1) ∗
        ⌜natNormalized rs ∧ natValue rs = natValue xs % natValue ms ∧ rs.length ≤ ms.length⌝ }} := by
  iintro %Φ ⟨#Hpkg, Hp, Ht, Htc, Hx, Hm⟩ HΦ
  have frame := division_frame (GF := GF) slice.nil t x m [] ts xs ms
    (some dx) (some dm) (by simp [divisionAlias]) (by simp [divisionAlias])
  have call := div p sn _ _ _ _ _ _ _ _ nx nm hne size frame
  simp only [operand] at call
  wp_apply call $$ [Hp Ht Htc Hx Hm] as %q %r
    ⟨%qs, %rs, Hp, ⟨Hx, Hm⟩, -, -, -, Hr, Hrc, -, %nr, %he, %hl⟩
  · iframe Hp Ht Htc Hx Hm
    isplitr
    · iapply ownSlice_nil
    iapply ownSliceCap_nil
  iapply HΦ
  iexists rs
  iframe
  ipureintro
  refine ⟨nr, ?_, ?_⟩
  · rw [he, Int.add_comm, Int.mul_comm, Int.add_mul_emod_self_left,
      Int.emod_eq_of_lt (natValue_nonneg _) hl]
  apply Nat.le_of_not_gt
  intro h
  have := natValue_lt_of_length_lt ms rs nr h
  omega

def montPair (z zz : Loc) (n : w64) (m a : Int) (e : Nat) : IProp GF :=
  iprop(∃ (u t : GoSlice) (us ts : List w64), z ↦ u ∗ zz ↦ t ∗
    u ↦* us ∗ ownSliceCap w64 u (DFrac.own 1) ∗ t ↦* ts ∗ ownSliceCap w64 t (DFrac.own 1) ∗
    ⌜u.len = n ∧ MontRep m (sint.nat n) (a^e) (natValue us)⌝)

variable [package_sem : math.big.Assumptions]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem wp_montgomeryPowerFor {P : Int → Prop}
    (div : magnitudeDivFor (GF := GF) (hG := hG) P)
    (make : nat.make.spec (GF := GF) (hG := hG))
    (setWord : nat.setWord.spec (GF := GF) (hG := hG))
    (lsh : nat.lsh.spec (GF := GF) (hG := hG))
    (mont : nat.montgomery.spec (GF := GF) (hG := hG))
    (cmp : nat.cmp.spec (GF := GF) (hG := hG))
    (sub : nat.sub.spec (GF := GF) (hG := hG))
    (norm : nat.norm.spec (GF := GF) (hG := hG))
    (p : Loc) (sn : w64) (s x y m : GoSlice) (ws xs ys ms : List w64) (dx dy dm : DFrac)
    (nx : natNormalized xs) (nm : natNormalized ms) (odd : natValue ms % 2 = 1) (size : P (natValue ms)) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ optionalStack p sn ∗
        s ↦* ws ∗ ownSliceCap w64 s (DFrac.own 1) ∗ x ↦*{dx} xs ∗ y ↦*{dy} ys ∗ m ↦*{dm} ms }}
      (App (App (App (App (Val (s @!! nat.ty @!! go!"expNNMontgomery")) (Val #p)) (Val #x))
        (Val #y)) (Val #m))
    {{ (r : GoSlice), RET #r; ∃ rs : List w64, optionalStack p sn ∗
        x ↦*{dx} xs ∗ y ↦*{dy} ys ∗ m ↦*{dm} ms ∗ r ↦* rs ∗ ownSliceCap w64 r (DFrac.own 1) ∗
        ⌜natNormalized rs ∧ natValue rs = natValue xs ^ (natValue ys).toNat % natValue ms⌝ }} := by
  wp_start as ⟨Hp, Hs, Hsc, Hx, Hy, Hm⟩
  ihave %lx := ownSlice_len $$ Hx
  ihave %lm := ownSlice_len $$ Hm
  ihave %ly := ownSlice_len $$ Hy
  ihave %bm := words_bound _ _ _ $$ Hm
  unfold maxAddr at bm
  have ne : ms ≠ [] := by intro he; subst ms; contradiction
  have pos := natValue_pos ms ne nm
  have lm' := List.length_pos_iff.mpr ne
  wp_auto
  wp_bind (If _ _ _)
  iapply (wp_wand (Φ := fun ret => iprop(⌜ret = executeVal⌝ ∗ optionalStack p sn ∗
    stk_ptr ↦ p ∗ m_ptr ↦ m ∗ m ↦*{dm} ms ∗ ∃ (a : GoSlice) (us : List w64) (dq : DFrac),
    x_ptr ↦ a ∗ a ↦*{dq} us ∗ (a ↦*{dq} us -∗ x ↦*{dx} xs) ∗
    ⌜us.length ≤ ms.length ∧ natValue us % natValue ms = natValue xs % natValue ms⌝)))
    $$ [Hp stk m Hm x Hx]
  · wp_if_destruct
    · wp_apply wp_reduce div p sn slice.nil x m [] xs ms dx dm nx nm ne size $$ [Hp Hx Hm] as
        %q %a ⟨%us, Hp, Hx, Hm, Hu, -, -, %vu, %lu⟩
      · iframe Hp Hx Hm
        isplitr
        · iapply ownSlice_nil
        iapply ownSliceCap_nil
      iframe Hp stk m Hm
      isplitr
      · ipureintro; rfl
      iexists a, us, DFrac.own 1
      iframe x Hu
      isplitl
      · iintro _; iframe
      ipureintro; exact ⟨lu, by rw [vu, Int.emod_emod]⟩
    iframe Hp stk m Hm
    iexists x, xs, dx
    iframe x Hx
    isplitr
    · iintro H; iframe
    ipureintro; exact ⟨by word, rfl⟩
  iintro %ret ⟨%hr, Hp, stk, m, Hm, %a, %us, %dq, x, Hu, Hret, %lu, %vu⟩
  subst ret
  ihave %la := ownSlice_len $$ Hu
  wp_auto
  wp_bind (If _ _ _)
  iapply (wp_wand (Φ := fun ret => iprop(⌜ret = executeVal⌝ ∗ numWords_ptr ↦ m.len ∗
    ∃ (b : GoSlice) (vs : List w64) (df : DFrac),
    x_ptr ↦ b ∗ b ↦*{df} vs ∗ (b ↦*{df} vs -∗ x ↦*{dx} xs) ∗
    ⌜b.len = m.len ∧ natValue vs % natValue ms = natValue xs % natValue ms⌝)))
    $$ [numWords x Hu Hret]
  · wp_if_destruct
    · wp_apply wp_slice_make2 (V := w64) m.len as %b ⟨Hb, -⟩
      · ipureintro; word
      ihave %lb := ownSlice_len $$ Hb
      wp_apply wp_slice_copy b _ a us dq $$ [$Hb $Hu] as %len ⟨-, Hb, Hu⟩
      ihave Hx := Hret $$ Hu
      rw [List.length_replicate, ← lm.1, List.take_of_length_le lu, List.drop_replicate,
        show zero_val w64 = W64 0 from rfl]
      iframe numWords
      isplitr
      · ipureintro; rfl
      iexists b, _, DFrac.own 1
      iframe x Hb
      isplitl
      · iintro _; iframe
      ipureintro
      rw [natValue_pad]
      exact ⟨by rw [List.length_replicate] at lb; word, vu⟩
    iframe numWords
    iexists a, us, dq
    iframe
    ipureintro; exact ⟨by word, vu⟩
  iintro %ret ⟨%hr, numWords, %b, %vs, %df, x, Hx, Hback, %lb, %vb⟩
  subst ret
  obtain ⟨w, tail, eq⟩ := List.exists_cons_of_ne_nil ne
  have hi : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z m.len := by word
  wp_auto
  rw [ite_eq_left hi]
  wp_apply wp_load_slice_index m (sint.Z (W64 0)) ms dm w hi.1 $$ [Hm] as Hm
  · iframe; ipureintro; rw [eq]; rfl
  try wp_auto
  rw [ite_eq_left hi]
  wp_apply wp_load_slice_index m (sint.Z (W64 0)) ms dm w hi.1 $$ [Hm] as Hm
  · iframe; ipureintro; rw [eq]; rfl
  ihave HI : (∃ i k t : w64, "i" ∷ i_ptr ↦ i ∗ "k0" ∷ k0_ptr ↦ k ∗ "t" ∷ t_ptr ↦ t ∗
      "%state" ∷ ⌜LowInverse (natValue ms) i k t⌝ : IProp GF) $$ [i k0 t]
  · iexists (W64 1), (W64 2 - w), (w - W64 1)
    iframe
    ipureintro
    rw [eq, natValue] at odd
    rw [eq]
    exact LowInverse.start w tail (by omega)
  wp_for HI
  have bound := state.index
  by_cases h : sint.Z i < sint.Z (W64 64)
  · rw [decide_eq_true h, ite_eq_left rfl]
    wp_auto
    wp_for_post
    iframe
    iexists (i <<< W64 1), (k*(t*t + W64 1)), (t*t)
    iframe
    ipureintro; exact state.step (by word)
  rw [decide_eq_false h, ite_eq_right (by decide), ite_eq_right (by decide)]
  have hk := state.finish (by word)
  wp_auto
  wp_apply setWord slice.nil [] (W64 1) $$ [] as %rr ⟨Hrr, Hrrc, -⟩
  · isplitr
    · iapply ownSlice_nil
    iapply ownSliceCap_nil
  let shift := W64 2 * m.len * W64 64
  have shift_eq : shift.toNat = 64 * (ms.length + ms.length) := by unfold shift; word
  have call := lsh slice.nil rr [] [W64 1] (some (DFrac.own 1)) shift
    (by simp [sameInput]) (by simp [natNormalized])
  simp only [operand] at call
  wp_apply call $$ [Hrr] as %zz ⟨%ps, Hzz, Hzzc, -, Hrr, %np, %vp⟩
  · iframe Hrr
    isplitr
    · iapply ownSlice_nil
    iapply ownSliceCap_nil
  rw [show natValue [W64 1] = 1 from rfl, Int.one_mul, shift_eq, Int.pow_mul, Int.pow_add] at vp
  change natValue ps = radix ms.length * radix ms.length at vp
  wp_apply wp_reduce div p sn rr zz m [W64 1] ps ms _ _ np nm ne size
    $$ [$Hp $Hrr $Hrrc $Hzz $Hm] as %q %r ⟨%rs, Hp, Hzz, Hm, Hr, Hrc, %nr, %vr, %lr⟩
  ihave %lp := ownSlice_len $$ Hzz
  ihave %wp := ownSlice_wf $$ Hzz
  ihave %lr' := ownSlice_len $$ Hr
  rw [vp] at vr
  wp_bind (If _ _ _)
  iapply (wp_wand (Φ := fun ret => iprop(⌜ret = executeVal⌝ ∗ numWords_ptr ↦ m.len ∗
    ∃ (a t : GoSlice) (as' ts : List w64), RR_ptr ↦ a ∗ zz_ptr ↦ t ∗ a ↦* as' ∗ (a ↦* as' -∗ t ↦* ts) ∗
      ownSliceCap w64 t (DFrac.own 1) ∗
      ⌜a.len = m.len ∧ natValue as' = natValue rs⌝)))
    $$ [numWords RR zz Hr Hrc Hzz Hzzc]
  · wp_if_destruct
    · have hr : 1 ≤ radix ms.length := by
        have : 0 < radix ms.length := Int.pow_pos (by decide)
        omega
      have lps : ms.length ≤ ps.length := by
        apply Nat.le_of_not_gt
        intro h
        have h1 := natValue_lt_radix ps
        have h2 := radix_mono (Nat.le_of_lt h)
        have h3 := Int.mul_le_mul_of_nonneg_left hr (show 0 ≤ radix ms.length by omega)
        rw [Int.mul_one] at h3
        omega
      have hc : sint.Z m.len ≤ sint.Z zz.cap := by word
      wp_method_call
      wp_auto
      wp_apply wp_make_owned make zz ps m.len lm.2 (.inl hc) zz rfl rfl
        $$ [$Hzz $Hzzc] as %t ⟨%ts, Ht, Htc, -, -, %ht⟩
      ihave %lt := ownSlice_len $$ Ht
      have len : ts.length = ms.length := by rw [lt.1, ht.1, lm.1]
      have eq := (ht.2 hc).2
      rw [List.take_of_length_le (by omega : ts.length ≤ ps.length), ← lm.1] at eq
      have vz : natValue ts = 0 := by
        rw [eq, take_mod _ _ lps, vp, Int.mul_emod_right]
      wp_apply wp_slice_copy t ts r rs _ $$ [$Ht $Hr] as %len' ⟨-, Ht, -⟩
      rw [List.take_of_length_le (by omega : rs.length ≤ ts.length)]
      iframe numWords
      isplitr
      · ipureintro; rfl
      iexists t, t, rs ++ ts.drop rs.length, rs ++ ts.drop rs.length
      iframe
      isplitr
      · iintro H; iframe
      ipureintro
      refine ⟨ht.1, ?_⟩
      have h := natValue_append (ts.take rs.length) (ts.drop rs.length)
      rw [List.take_append_drop, List.length_take, Nat.min_eq_left (by omega), vz] at h
      have := natValue_nonneg (ts.take rs.length)
      have := Int.mul_nonneg (Int.le_of_lt (radix_pos rs.length)) (natValue_nonneg (ts.drop rs.length))
      rw [natValue_append]; omega
    iframe numWords
    iexists r, zz, rs, ps
    iframe RR zz Hr Hzzc
    isplitl
    · iintro _; iframe
    ipureintro; exact ⟨by word, rfl⟩
  iintro %ret ⟨%hr, numWords, %rr', %tmp, %rrs, %ts, RR, zz, Hrr, Htmp, Htc, %lrr, %vrr⟩
  subst ret
  wp_auto
  wp_apply wp_slice_make2 (V := w64) m.len as %one ⟨Ho, -⟩
  · ipureintro; word
  ihave %lo := ownSlice_len $$ Ho
  rw [List.length_replicate] at lo
  have lone : one.len = m.len := by word
  rw [ite_eq_left (show 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z one.len by word)]
  wp_apply wp_store_slice_index one (sint.Z (W64 0)) _ (W64 1) $$ [Ho] as Ho
  · iframe; ipureintro; rw [List.length_replicate]; word
  rw [← lm.1, show zero_val w64 = W64 0 from rfl,
    show ms.length = ms.length - 1 + 1 by omega, List.replicate_succ, List.set_cons_zero]
  try wp_auto
  ihave HT := slots_start powers_ptr $$ powers
  icases slots_next powers_ptr 0 (by decide) $$ HT with ⟨He, HT⟩
  rw [show ((0 : Nat) : _root_.Int) = sint.Z (W64 0) from rfl]
  wp_method_call
  wp_auto
  let os := W64 1 :: List.replicate (ms.length - 1) (W64 0)
  have vo : natValue os = 1 := natValue_pad [W64 1] _
  have hrr : natValue ms ∣ natValue rrs - radix (sint.nat m.len) * radix (sint.nat m.len) := by
    rw [← lm.1, vrr, vr]
    exact Int.dvd_iff_emod_eq_zero.mpr
      (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (Int.emod_emod _ _))
  have lenM : 0 < sint.Z m.len := by word
  wp_apply mont slice.nil one rr' m [] os rrs ms _ _ _ (-k) m.len lone lrr rfl lenM pos hk
    $$ [Ho Hrr Hm] as %s0 ⟨%ws0, H0, -, -, Ho, Hrr, Hm, %l0, %h0, -⟩
  · iframe Ho Hrr Hm
    isplitr
    · iapply ownSlice_nil
    iapply ownSliceCap_nil
  wp_auto
  ipersist He
  ipersist H0
  rw [show sint.Z (W64 0) = ((0 : Nat) : _root_.Int) from rfl]
  have rep0 := MontRep.encode hk h0 hrr
  rw [vo] at rep0
  ihave #Hnil : powers powers_ptr 0 (natValue ms) (natValue vs) m.len $$ []
  · unfold powers
    imodintro
    iintro %j %hj
    omega
  ihave #Hpow := powers_extend powers_ptr 0 _ _ _ s0 ws0 l0
    (by rw [Int.pow_zero]; exact rep0) $$ [$Hnil $He $H0]
  icases slots_next powers_ptr 1 (by decide) $$ HT with ⟨He1, HT⟩
  rw [show ((1 : Nat) : _root_.Int) = sint.Z (W64 1) from rfl]
  wp_method_call
  wp_auto
  wp_apply mont slice.nil b rr' m [] vs rrs ms df _ _ (-k) m.len lb lrr rfl lenM pos hk
    $$ [Hx Hrr Hm] as %s1 ⟨%ws1, H1, -, -, Hx, Hrr, Hm, %l1, %h1, -⟩
  · iframe Hx Hrr Hm
    isplitr
    · iapply ownSlice_nil
    iapply ownSliceCap_nil
  try wp_auto
  ipersist He1
  ipersist H1
  rw [show sint.Z (W64 1) = ((1 : Nat) : _root_.Int) from rfl]
  have rep1 := MontRep.encode hk h1 hrr
  ihave #Hpow2 := powers_extend powers_ptr 1 _ _ _ s1 ws1 l1
    (by rw [Int.pow_one]; exact rep1) $$ [$Hpow $He1 $H1]
  ihave Hx := Hback $$ Hx
  ihave Htmp := Htmp $$ Hrr



  ihave HI : (∃ j : w64, "i" ∷ i_ptr ↦ j ∗ "m" ∷ m_ptr ↦ m ∗ "k0" ∷ k0_ptr ↦ -k ∗
      "numWords" ∷ numWords_ptr ↦ m.len ∗ "Hm" ∷ m ↦*{dm} ms ∗
      "HT" ∷ slots powers_ptr (sint.nat j) ∗
      "HP" ∷ powers powers_ptr (sint.nat j) (natValue ms) (natValue vs) m.len ∗
      "%hj" ∷ ⌜2 ≤ sint.Z j ∧ sint.Z j ≤ 16⌝ : IProp GF) $$ [i m k0 numWords Hm HT]
  · iexists (W64 2)
    rw [show sint.nat (W64 2) = 1+1 from rfl]
    iframe
    isplitr
    · iexact Hpow2
    ipureintro; decide
  wp_for HI
  by_cases step : sint.Z j < sint.Z (W64 16)
  · rw [decide_eq_true step, ite_eq_left rfl]
    wp_auto
    have lt : sint.nat j < 16 := by word
    let prev := sint.nat j - 1
    have he : sint.Z (j-W64 1) = (prev : _root_.Int) := by unfold prev; word
    have hs : prev+1 = sint.nat j := by unfold prev; word
    icases slots_next powers_ptr _ lt $$ HT with ⟨Hslot, HT⟩
    ihave #HP' := HP
    icases powers_get powers_ptr _ _ _ _ prev (by omega) $$ HP' with ⟨%f, %fs, #Hf, #Hfs, %lf, %hf⟩
    have ej : (sint.nat j : _root_.Int) = sint.Z j := by word
    rw [ite_eq_left (by word), he, ej]
    wp_auto
    try rw [show sint.Z (W64 1) = ((1 : Nat) : _root_.Int) from rfl]
    try wp_auto
    rw [ite_eq_left (by word)]
    wp_auto
    wp_method_call
    wp_auto
    wp_apply mont slice.nil f s1 m [] fs ws1 ms DFrac.discard DFrac.discard dm (-k) m.len
      lf l1 rfl lenM pos hk $$ [Hm] as %g ⟨%gs, Hg, -, -, -, -, Hm, %lg, %hg, -⟩
    · iframe Hfs H1 Hm
      isplitr
      · iapply ownSlice_nil
      iapply ownSliceCap_nil
    try wp_auto
    rw [ite_eq_left (by word)]
    wp_auto
    wp_for_post_core
    ipersist Hslot
    ipersist Hg
    rw [← ej]
    have hv := MontRep.mul hk hf rep1 hg
    rw [← Int.pow_succ, Nat.succ_eq_add_one, hs] at hv
    ihave #Hnew := powers_extend powers_ptr _ _ _ _ g gs lg hv $$ [$HP' $Hslot $Hg]
    wp_auto
    iframe
    iexists (j+W64 1)
    rw [show sint.nat (j+W64 1) = sint.nat j + 1 by word]
    iframe
    isplitr
    · iexact Hnew
    ipureintro; word
  rw [decide_eq_false step, ite_eq_right (by decide), ite_eq_right (by decide)]
  rw [show sint.nat j = 16 by word]
  ihave #Htable := HP
  wp_auto
  wp_method_call
  wp_auto
  wp_apply wp_make_owned make s ws m.len lm.2 (.inr (by omega)) s rfl rfl $$ [$Hs $Hsc] as
    %z ⟨%zs, Hz, Hzc, -, -, %hz⟩
  try rw [show sint.Z (W64 0) = ((0 : Nat) : _root_.Int) from rfl]
  try wp_auto
  ihave %lz := ownSlice_len $$ Hz
  wp_apply wp_slice_copy z zs s0 ws0 DFrac.discard $$ [$Hz $H0] as %len ⟨-, Hz, -⟩
  ihave %lz0 := ownSlice_len $$ H0
  wp_method_call
  wp_auto
  wp_apply wp_make_owned make tmp ts m.len lm.2 (.inr (by omega)) tmp rfl rfl $$ [$Htmp $Htc] as
    %t0 ⟨%ts0, Ht, Htc, -, -, %ht⟩
  have eqz : zs.length = ws0.length := by rw [lz.1, lz0.1, hz.1, l0]
  rw [eqz, List.take_length, List.drop_of_length_le (Nat.le_of_eq eqz), List.append_nil]
  let pair := montPair (GF := GF) z_ptr zz_ptr m.len (natValue ms) (natValue vs)
  ihave HI : (∃ i : w64, "i" ∷ i_ptr ↦ i ∗ "y" ∷ y_ptr ↦ y ∗ "Hy" ∷ y ↦*{dy} ys ∗
      "m" ∷ m_ptr ↦ m ∗ "k0" ∷ k0_ptr ↦ -k ∗ "numWords" ∷ numWords_ptr ↦ m.len ∗
      "Hm" ∷ m ↦*{dm} ms ∗ "HP" ∷ pair (natValue (ys.drop (sint.Z i + 1).toNat)).toNat ∗
      "%hi" ∷ ⌜-1 ≤ sint.Z i ∧ sint.Z i < sint.Z y.len⌝ : IProp GF)
      $$ [i y Hy m k0 numWords Hm z zz Hz Hzc Ht Htc]
  · iexists (y.len - W64 1)
    iframe i y Hy m k0 numWords Hm
    isplitl
    · unfold pair montPair
      iexists z, t0, ws0, ts0
      iframe
      ipureintro
      rw [show (sint.Z (y.len-W64 1) + 1).toNat = ys.length by word, List.drop_length,
        show (natValue []).toNat = 0 from rfl, Int.pow_zero]
      exact ⟨hz.1, rep0⟩
    ipureintro; word
  wp_for HI
  by_cases more : sint.Z (W64 0) ≤ sint.Z i
  · rw [decide_eq_true more, ite_eq_left rfl]
    wp_auto
    have inRange : 0 ≤ sint.Z i ∧ sint.Z i < sint.Z y.len := by word
    have idx : sint.nat i < ys.length := by word
    obtain ⟨d, hd⟩ : ∃ d, ys[sint.nat i]? = some d := ⟨_, List.getElem?_eq_getElem idx⟩
    rw [ite_eq_left inRange]
    wp_apply wp_load_slice_index y (sint.Z i) ys dy d inRange.1 $$ [Hy] as Hy
    · iframe; ipureintro; exact hd
    let hi := (natValue (ys.drop (sint.Z i + 1).toNat)).toNat
    ihave HJ : (∃ (j v : w64) (e : Nat),
        "i" ∷ i_ptr ↦ i ∗ "y" ∷ y_ptr ↦ y ∗ "j" ∷ j_ptr ↦ j ∗ "yi" ∷ yi_ptr ↦ v ∗
        "m" ∷ m_ptr ↦ m ∗ "k0" ∷ k0_ptr ↦ -k ∗ "numWords" ∷ numWords_ptr ↦ m.len ∗
        "Hm" ∷ m ↦*{dm} ms ∗ "HP" ∷ pair e ∗ "%hw" ∷ ⌜ExpWindow hi d j v e⌝ : IProp GF)
        $$ [i y j yi m k0 numWords Hm HP]
    · iexists (W64 0), d, hi
      iframe
      ipureintro; exact ExpWindow.start _ _
    wp_for HJ
    have hj := hw.bound
    by_cases next : sint.Z j < sint.Z (W64 64)
    · rw [decide_eq_true next, ite_eq_left rfl]
      wp_auto
      wp_bind (If (Val _) _ _)
      iapply (wp_wand (Φ := fun ret => iprop(⌜ret = #(decide (i ≠ y.len - W64 1 ∨ j ≠ W64 0))⌝ ∗
          j_ptr ↦ j))) $$ [j]
      · wp_if_destruct <;> iframe <;> ipureintro
        · simp
        rw [decide_eq_true (Or.inl Hif)]
      iintro %ret ⟨%hr, j⟩
      subst ret
      wp_auto
      wp_bind (If _ _ _)
      iapply (wp_wand (Φ := fun ret => iprop(⌜ret = executeVal⌝ ∗ m_ptr ↦ m ∗ k0_ptr ↦ -k ∗
          numWords_ptr ↦ m.len ∗ m ↦*{dm} ms ∗ pair (e*16)))) $$ [m k0 numWords Hm HP]
      · unfold pair montPair
        icases HP with ⟨%u, %t, %us, %ts, z, zz, Hu, Huc, Ht, Htc, %lu, %hu⟩
        wp_if_destruct
        · wp_method_call
          wp_auto
          wp_apply wp_montSquare mont t u m ts us ms dm (-k) lu lenM pos hk _ _ hu
            $$ [$Ht $Htc $Hu $Hm] as %t1 ⟨%ts1, Ht, Htc, Hu, Hm, %lt1, %ht1⟩
          wp_method_call
          wp_auto
          wp_apply wp_montSquare mont u t1 m us ts1 ms dm (-k) lt1 lenM pos hk _ _ ht1
            $$ [$Hu $Huc $Ht $Hm] as %u2 ⟨%us2, Hu, Huc, Ht, Hm, %lu2, %hu2⟩
          wp_method_call
          wp_auto
          wp_apply wp_montSquare mont t1 u2 m ts1 us2 ms dm (-k) lu2 lenM pos hk _ _ hu2
            $$ [$Ht $Htc $Hu $Hm] as %t3 ⟨%ts3, Ht, Htc, Hu, Hm, %lt3, %ht3⟩
          wp_method_call
          wp_auto
          wp_apply wp_montSquare mont u2 t3 m us2 ts3 ms dm (-k) lt3 lenM pos hk _ _ ht3
            $$ [$Hu $Huc $Ht $Hm] as %u4 ⟨%us4, Hu, Huc, Ht, Hm, %lu4, %hu4⟩
          iframe
          ipureintro
          rw [show e*16 = e*2*2*2*2 by omega]
          exact ⟨rfl, lu4, hu4⟩
        have h0 : hi = 0 := by
          unfold hi
          rw [List.drop_eq_nil_of_le (by word)]; rfl
        have ee := hw.first h0 (by grind)
        rw [ee] at hu
        rw [ee]
        iframe m k0 numWords Hm
        iexists u, t, us, ts
        iframe
        ipureintro; exact ⟨lu, hu⟩
      iintro %ret ⟨%hr, m, k0, numWords, Hm, HP⟩
      subst ret
      unfold pair montPair
      icases HP with ⟨%u, %t, %us, %ts, z, zz, Hu, Huc, Ht, Htc, %lu, %hu⟩
      wp_auto
      have digit := digit_lt v
      have ev : sint.Z (v >>> W64 60) = (windowDigit v : _root_.Int) := by
        unfold windowDigit at *
        word
      rw [ite_eq_left (by omega), ev]
      icases powers_get powers_ptr _ _ _ _ (windowDigit v) digit $$ Htable
        with ⟨%f, %fs, #Hf, #Hfs, %lf, %hf⟩
      wp_auto
      wp_method_call
      wp_auto
      wp_apply mont t u f m ts us fs ms _ DFrac.discard dm (-k) m.len lu lf rfl lenM pos hk
        $$ [$Ht $Htc $Hu $Hfs $Hm] as %r' ⟨%rs', Hr, Hrc, -, Hu, -, Hm, %lr', %hr', -⟩
      have rep := MontRep.mul hk hu hf hr'
      rw [← Int.pow_add] at rep
      wp_for_post
      iframe
      iexists (j+W64 4), (v <<< W64 4), (e*16 + windowDigit v)
      iframe i y j yi m k0 numWords Hm
      isplitl
      · iexists r', u, rs', us
        iframe
        ipureintro; exact ⟨lr', rep⟩
      ipureintro; exact hw.step (by word)
    rw [decide_eq_false next, ite_eq_right (by decide), ite_eq_right (by decide)]
    have he : e = (natValue (ys.drop (sint.nat i))).toNat := by
      have hd' : ys.drop (sint.nat i) = d :: ys.drop (sint.nat i + 1) := by
        rw [List.getElem?_eq_getElem idx] at hd
        rw [List.drop_eq_getElem_cons idx, Option.some.inj hd]
      rw [hd', exponent_cons, hw.finish (by word)]
      unfold hi
      rw [show (sint.Z i + 1).toNat = sint.nat i + 1 by word]
    wp_for_post
    iframe
    iexists i - W64 1
    rw [show (sint.Z (i-W64 1)+1).toNat = sint.nat i by word, he]
    iframe
    ipureintro; word
  rw [decide_eq_false more, ite_eq_right (by decide), ite_eq_right (by decide)]
  rw [show (sint.Z i + 1).toNat = 0 by word, List.drop_zero]
  unfold pair montPair
  icases HP with ⟨%u, %t, %us, %ts, z, zz, Hu, Huc, Ht, Htc, %lu, %hu⟩
  wp_auto
  wp_method_call
  wp_auto
  wp_apply mont t u one m ts us os ms _ _ dm (-k) m.len lu lone rfl lenM pos hk
    $$ [$Ht $Htc $Hu $Ho $Hm] as %f ⟨%fs, Hf, Hfc, -, -, -, Hm, %lf, %hf, %bound⟩
  have ble := bound vo
  rw [vo] at hf
  have value := (MontRep.decode hk hu hf).trans (pow_congr_mod vb (natValue ys).toNat)
  ihave %lenf := ownSlice_len $$ Hf
  have length : fs.length = ms.length := by rw [lenf.1, lf, lm.1]
  wp_bind (If _ _ _)
  iapply (wp_wand (Φ := fun ret => iprop(⌜ret = executeVal⌝ ∗ m ↦*{dm} ms ∗
      ∃ (o : GoSlice) (os : List w64), zz_ptr ↦ o ∗ o ↦* os ∗ ownSliceCap w64 o (DFrac.own 1) ∗
        ⌜natValue os = natValue fs % natValue ms⌝))) $$ [zz m Hf Hfc Hm]
  · wp_method_call
    wp_auto
    wp_apply cmp f m fs ms _ dm (by omega) (fun _ => nm) $$ [$Hf $Hm] as ⟨Hf, Hm⟩
    wp_if_destruct
    · have eqf : natValue fs = natValue ms := by
        by_cases hlt : natValue fs < natValue ms
        · rw [Int.sign_eq_neg_one_of_neg (by omega)] at Hif; contradiction
        omega
      have nf := normalized_equal fs ms nm length eqf
      wp_method_call
      wp_auto
      have call := sub f f m fs fs ms none (some dm) (by simp [sameInput])
        (by simp [sameInput]) nf nm (Int.le_of_eq eqf.symm)
      simp only [operand] at call
      wp_apply call $$ [$Hf $Hfc $Hm] as %o ⟨%os, Ho, Hoc, -, -, Hm, %no, %ho⟩
      wp_method_call
      wp_auto
      wp_apply cmp o m os ms _ dm (fun _ => no) (fun _ => nm) $$ [$Ho $Hm] as ⟨Ho, Hm⟩
      rw [Int.sign_eq_neg_one_of_neg (by omega)]
      wp_auto
      iframe
      ipureintro; simp [ho, eqf]
    have lt : natValue fs < natValue ms := by
      by_cases h : natValue fs = natValue ms
      · rw [h, Int.sub_self, Int.sign_zero] at Hif; exact absurd (by decide) Hif
      omega
    iframe
    ipureintro; exact (Int.emod_eq_of_lt (natValue_nonneg _) lt).symm
  iintro %ret ⟨%hr, Hm, %o, %os', zz, Ho, Hoc, %ho⟩
  subst ret
  wp_auto
  wp_method_call
  wp_auto
  wp_apply wp_norm_owned norm o os' $$ [$Ho $Hoc] as %r' ⟨%rs', Hr, Hrc, %he⟩
  iapply HΦ
  iexists rs'
  iframe
  ipureintro; exact ⟨he.2.2.1, he.2.2.2.trans (ho.trans value)⟩

theorem wp_montgomeryPower
    (div : magnitudeDiv (GF := GF) (hG := hG))
    (make : nat.make.spec (GF := GF) (hG := hG))
    (setWord : nat.setWord.spec (GF := GF) (hG := hG))
    (lsh : nat.lsh.spec (GF := GF) (hG := hG))
    (mont : nat.montgomery.spec (GF := GF) (hG := hG))
    (cmp : nat.cmp.spec (GF := GF) (hG := hG))
    (sub : nat.sub.spec (GF := GF) (hG := hG))
    (norm : nat.norm.spec (GF := GF) (hG := hG))
    (p : Loc) (sn : w64) (s x y m : GoSlice) (ws xs ys ms : List w64) (dx dy dm : DFrac)
    (nx : natNormalized xs) (nm : natNormalized ms) (odd : natValue ms % 2 = 1) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ optionalStack p sn ∗
        s ↦* ws ∗ ownSliceCap w64 s (DFrac.own 1) ∗ x ↦*{dx} xs ∗ y ↦*{dy} ys ∗ m ↦*{dm} ms }}
      (App (App (App (App (Val (s @!! nat.ty @!! go!"expNNMontgomery")) (Val #p)) (Val #x))
        (Val #y)) (Val #m))
    {{ (r : GoSlice), RET #r; ∃ rs : List w64, optionalStack p sn ∗
        x ↦*{dx} xs ∗ y ↦*{dy} ys ∗ m ↦*{dm} ms ∗ r ↦* rs ∗ ownSliceCap w64 r (DFrac.own 1) ∗
        ⌜natNormalized rs ∧ natValue rs = natValue xs ^ (natValue ys).toNat % natValue ms⌝ }} :=
  wp_montgomeryPowerFor (P := fun _ => True) (magnitudeDiv.unrestricted div)
    make setWord lsh mont cmp sub norm p sn s x y m ws xs ys ms dx dy dm nx nm odd trivial

end Perennial.math.big
