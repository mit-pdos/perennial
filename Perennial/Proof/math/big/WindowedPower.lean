/- Exponentiation with a power-of-two modulus. -/
module

public import Perennial.Proof.math.big.WindowPair
public import Perennial.Proof.math.big.PowerReduction
public import Perennial.Spec.math.big.nat__trunc
public import Perennial.Spec.math.big.nat__set

@[expose] public section

noncomputable section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

theorem low_word_mod_two (a : w64) (l : List w64) :
    natValue (a::l) % 2 = uint.Z (a &&& W64 1) := by
  have h := mask_word a (W64 1) (by decide)
  change uint.Z (a &&& W64 1) = uint.Z a % 2 at h
  rw [h, natValue]
  omega

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : math.big.Assumptions]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem wp_windowedPower {P : Int → Prop}
    (down : ∀ x y, x ≤ y → P y → P x)
    (prod : stackProduct (GF := GF) (hG := hG) P)
    (sqr : stackSquare (GF := GF) (hG := hG) P)
    (setWord : nat.setWord.spec (GF := GF) (hG := hG))
    (set : nat.set.spec (GF := GF) (hG := hG))
    (trunc : nat.trunc.spec (GF := GF) (hG := hG))
    (norm : nat.norm.spec (GF := GF) (hG := hG))
    (save : stack.save.spec (GF := GF) (hG := hG))
    (alloc : stack.nat.spec (GF := GF) (hG := hG))
    (restore : stack.restore.spec (GF := GF) (hG := hG))
    (p : Loc) (sn : w64) (s x y : GoSlice) (ws xs ys : List w64) (dx dy : DFrac) (u : w64)
    (nx : natNormalized xs) (hx : xs ≠ []) (ny : natNormalized ys) (hy : 1 < ys.length)
    (hu : 0 < u.toNat) (bound : u.toNat + 63 < 2^64) (size : P (2^u.toNat)) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ ownStack p sn ∗
        s ↦* ws ∗ ownSliceCap w64 s (DFrac.own 1) ∗ x ↦*{dx} xs ∗ ownSliceCap w64 x dx ∗ y ↦*{dy} ys }}
      (App (App (App (App (Val (s @!! nat.ty @!! go!"expNNWindowed")) (Val #p)) (Val #x))
        (Val #y)) (Val #u))
    {{ (r : GoSlice), RET #r; ∃ rs : List w64, ownStack p sn ∗
        x ↦*{dx} xs ∗ ownSliceCap w64 x dx ∗ y ↦*{dy} ys ∗ r ↦* rs ∗ ownSliceCap w64 r (DFrac.own 1) ∗
        ⌜natNormalized rs ∧ natValue rs = natValue xs ^ (natValue ys).toNat % 2^u.toNat⌝ }} := by
  wp_start as ⟨Hp, Hs, Hsc, Hx, Hxc, Hy⟩
  ihave %lx := ownSlice_len $$ Hx
  ihave %ly := ownSlice_len $$ Hy
  have hp := List.length_pos_iff.mpr hx
  wp_auto
  wp_apply wp_with_defer as %defer Hdefer

  rw [decide_eq_false (show ¬ sint.Z y.len ≤ sint.Z (W64 1) by word)]
  wp_auto
  rw [ite_eq_left (by word)]
  wp_apply wp_load_slice_index x (sint.Z (W64 0)) xs dx xs[0] (by decide) $$ [Hx] as Hx
  · iframe; ipureintro; exact List.getElem?_eq_getElem hp
  have parity : natValue xs % 2 = uint.Z (xs[0] &&& W64 1) := by
    cases xs with
    | nil => contradiction
    | cons a l => exact low_word_mod_two a l
  wp_if_destruct
  · wp_method_call
    wp_auto
    wp_apply setWord s ws (W64 0) $$ [$Hs $Hsc] as %r ⟨Hr, Hrc, -⟩
    iapply HΦ
    iexists _
    iframe
    ipureintro
    rw [even_power _ _ _ (by rw [Hif] at parity; exact parity) ny hy]
    simp [natNormalized, natValue]
  have odd : natValue xs % 2 = 1 := by unfold uint.Z at parity; word
  wp_if_destruct
  · wp_method_call
    wp_auto
    wp_apply setWord s ws (W64 1) $$ [$Hs $Hsc] as %r ⟨Hr, Hrc, -⟩
    iapply HΦ
    iexists _
    iframe
    ipureintro
    rw [show (W64 1).toNat = 1 from rfl, Int.pow_one,
      pow_congr_mod (show natValue xs % 2 = 1 % 2 from odd), Int.one_pow]
    exact ⟨by simp [natNormalized], rfl⟩
  iunfold ownStack at Hp
  icases Hp with ⟨%st, %base, Hp, Hbase, Hcap, %hsn⟩
  let a := st.w'
  wp_apply save p a $$ Hp as Hp
  let count := (u + W64 64 - W64 1) / W64 64
  have hc : 0 ≤ sint.Z count ∧ sint.Z count + 3 < 2^63 := by
    unfold count; word
  ihave Htop : (stackAfter p a : IProp GF) $$ [Hp Hcap]
  · unfold stackAfter stackTop a; ileft; iframe
  have cov : covers a (iprop(a ↦* base) : IProp GF) := by
    unfold covers; iintro H; iexists base; iframe; iintro H; iframe
  wp_apply wp_push_after alloc p a _ count hc.1 hc.2 cov $$ [$Htop $Hbase]
    as %t ⟨%vs, %b, Ht, %ht, Htop, He, Hbase⟩
  rename_i key_ptr
  irename i => idx
  let X := natValue xs
  let M := (2 : _root_.Int)^u.toNat
  ihave HT := slots_start powers_ptr $$ powers
  ihave HI : (∃ (j key : w64) (c : GoSlice) (A : IProp GF) (ts : List GoSlice),
      "idx" ∷ i_ptr ↦ j ∗ "key" ∷ key_ptr ↦ key ∗ "w" ∷ w_ptr ↦ count ∗ "stk" ∷ stk_ptr ↦ p ∗
      "Htop" ∷ stackAfter p c ∗ "HA" ∷ A ∗ "Ht" ∷ t ↦* vs ∗
      "HE" ∷ entries powers_ptr X M 0 0 ts ∗ "HT" ∷ slots powers_ptr ts.length ∗
      "%frame" ∷ ⌜TableFrame a c base A (t::ts)⌝ ∗
      "%hj" ∷ ⌜sint.Z j = ts.length ∧ ts.length ≤ 16⌝ : IProp GF)
      $$ [idx i w stk Htop He Hbase Ht HT]
  · iexists (W64 0), (zero_val w64), b, iprop(stackExtension a b t ∗ a ↦* base), []
    unfold stackAfter count
    iframe
    isplitl [Htop]
    · ileft; iframe
    isplitl [He Hbase]
    · unfold named; iframe
    isplitr
    · iapply entries_empty
    ipureintro; exact ⟨TableFrame.start _ _ _ _, by decide⟩
  wp_for HI
  by_cases step : sint.Z j < sint.Z (W64 16)
  · rw [decide_eq_true step, ite_eq_left (by decide)]
    wp_auto
    have lt : ts.length < 16 := by word
    icases slots_next powers_ptr _ lt $$ HT with ⟨Hslot, HT⟩
    have cv := entries.cover frame powers_ptr X M 0 vs
    wp_apply wp_push_after alloc p c _ count hc.1 hc.2 cv $$ [$Htop $HA $Ht $HE]
      as %r ⟨%rs, %d, Hr, %hr, Hd, Hex, HA, Ht, HE⟩
    rw [ite_eq_left (by word), hj.1]
    wp_auto
    ihave HE := entries.allocate powers_ptr X M ts r rs (hr.2.trans hr.1.symm)
      $$ [$HE $Hslot $Hr]
    wp_for_post
    iframe
    iexists (j + W64 1), j, d, iprop(stackExtension c d r ∗ A), (ts ++ [r])
    rw [List.length_append, List.length_singleton]
    iframe
    isplitl [Hd]
    · unfold named stackAfter; ileft; iframe
    isplitl [Hex HA]
    · unfold named; iframe
    ipureintro; exact ⟨frame.push d r, by word⟩
  rw [decide_eq_false step, ite_eq_right (by decide), ite_eq_right (by decide)]
  have length : ts.length = 16 := by word
  wp_auto

  have h0 : 0 < ts.length := by omega
  rw [entries.split powers_ptr X M 0 0 ts h0]
  icases HE with ⟨Hlo, He, Hhi⟩
  iunfold entry at He
  rw [show ((0 : Nat) : _root_.Int) = sint.Z (W64 0) from rfl]
  icases He with ⟨%r, %rs, Hslot, Hb, Hr, Hrc, %hb⟩
  icases natOne_of_init $$ Hpkg with ⟨%one, #Hone, #Hwords⟩
  wp_auto
  rw (occs := .pos [2]) [method_unfold]
  wp_auto
  have init := set r rs one [W64 1] (some .discard) (by simp [sameInput]) r rfl rfl
  simp only [operand] at init
  wp_apply init $$ [$Hr $Hrc $Hwords] as %r0 ⟨Hr0, Hrc0, Hb0, -⟩




  have hm : 1 < M := by
    unfold M
    exact_mod_cast Nat.one_lt_pow (by omega : u.toNat ≠ 0) (by decide : 1 < 2)
  rw [show sint.Z (W64 0) = ((0 : Nat) : _root_.Int) from rfl]
  ihave Hb := backing.trans ts[0] r r0 ⟨hb.2.1, by rw [hb.1]; omega⟩ $$ [$Hb $Hb0]
  have small {z : Int} (j : Nat) (he : z = X^j % M) : P z := by
    rw [he]
    exact down _ _ (Int.le_of_lt (Int.emod_lt_of_pos _ (by omega : 0 < M))) size
  ihave H0 := entry.write powers_ptr X M 0 ts[0] r0 [W64 1] hb.1 hb.2.1
    (by simp [natNormalized]) (by rw [Int.pow_zero, Int.emod_eq_of_lt (by decide) hm]; rfl)
    $$ [$Hslot $Hb $Hr0 $Hrc0]
  ihave HE : entries powers_ptr X M 1 0 ts $$ [Hlo H0 Hhi]
  · rw [entries.next _ _ _ 0 _ h0]; iframe
  have h1 : 1 < ts.length := by omega
  rw [entries.split powers_ptr X M 1 1 ts h1]
  icases HE with ⟨Hlo, He, Hhi⟩
  iunfold entry at He
  icases He with ⟨%r, %rs, Hslot, Hb, Hr, Hrc, %hb⟩
  rw [show ((1 : Nat) : _root_.Int) = sint.Z (W64 1) from rfl]
  rw (occs := .pos [2]) [method_unfold]
  wp_auto
  have first := trunc r x rs xs (some dx) u (by simp [sameInput]) (fun _ => nx) bound
  simp only [operand] at first
  wp_apply first $$ [$Hr $Hrc $Hx] as %r1 ⟨%rs1, Hr1, Hrc1, Hb1, Hx, %hv⟩
  rw [show sint.Z (W64 1) = ((1 : Nat) : _root_.Int) from rfl]
  ihave Hb := backing.trans ts[1] r r1 ⟨hb.2.1, by rw [hb.1]; omega⟩ $$ [$Hb $Hb1]
  ihave H1 := entry.write powers_ptr X M 1 ts[1] r1 rs1 hb.1 hb.2.1 hv.1
    (by rw [Int.pow_one]; exact hv.2) $$ [$Hslot $Hb $Hr1 $Hrc1]
  ihave HE : entries powers_ptr X M 2 0 ts $$ [Hlo H1 Hhi]
  · rw [entries.next _ _ _ 1 _ h1]; iframe
  ihave HI : (∃ k : w64,
      "i" ∷ i_ptr ↦ k ∗ "stk" ∷ stk_ptr ↦ p ∗ "logM" ∷ logM_ptr ↦ u ∗ "x" ∷ x_ptr ↦ x ∗
      "Htop" ∷ stackAfter p c ∗ "HA" ∷ A ∗ "Ht" ∷ t ↦* vs ∗
      "HE" ∷ entries powers_ptr X M (sint.nat k) 0 ts ∗ "Hx" ∷ x ↦*{dx} xs ∗
      "Hxc" ∷ ownSliceCap w64 x dx ∗
      "%hk" ∷ ⌜2 ≤ sint.Z k ∧ sint.Z k ≤ 16 ∧ sint.Z k % 2 = 0⌝ : IProp GF)
      $$ [i stk logM x Htop HA Ht HE Hx Hxc]
  · iexists (W64 2)
    rw [show sint.nat (W64 2) = 2 from rfl]
    iframe; ipureintro; decide
  wp_for HI
  by_cases step : sint.Z k < sint.Z (W64 16)
  · rw [decide_eq_true step, ite_eq_left (by decide)]
    wp_auto
    let i := sint.nat k
    let j := i/2
    have hi : i < ts.length := by unfold i; word
    have hj : j < (ts.take i).length := by rw [List.length_take]; unfold j i; word
    rw [entries.split powers_ptr X M i i ts hi, entries.split powers_ptr X M i j (ts.take i) hj]
    icases HE with ⟨⟨Hl, Hsrc, Hm⟩, Hdst, Hh⟩
    iunfold entry at Hsrc Hdst
    icases Hsrc with ⟨%src, %ss, Hps, Hbs, Hsrc, Hscap, %hs⟩
    icases Hdst with ⟨%dst, %ds, Hpd, Hbd, Hdst, Hdcap, %hd⟩
    have ej : sint.Z (BitVec.sdiv k (W64 2)) = (j : _root_.Int) := by unfold j i; word
    have ei : sint.Z k = (i : _root_.Int) := by unfold i; word
    have ei1 : sint.Z (k+W64 1) = ((i+1 : Nat) : _root_.Int) := by unfold i; word
    rw [ite_eq_left (by omega), ej]
    wp_auto
    rw [ite_eq_left (by word), ei]
    wp_auto
    rw [ite_eq_left (by word), ei1]
    wp_auto
    rw (occs := .pos [2]) [method_unfold]
    wp_auto
    let G := tablePair A t vs powers_ptr X M i i j ts hi hj dst src
    ihave HG : G $$ [HA Ht Hl Hbs Hm Hbd Hh]
    · unfold G tablePair; iframe
    have borrow := tablePair.cover frame vs powers_ptr X M i i j hi hj dst src ss hd.1 hs.1
    have source := hs.2.2 (by rw [List.length_take] at hj; omega)
    wp_apply sqr p c G dst src ds ss (DFrac.own 1) borrow source.1 (small _ source.2)
      $$ [$Htop $HG $Hdst $Hdcap $Hsrc $Hscap]
      as %out ⟨%os, Htop, HG, Hback, Ho, Hoc, Hsrc, Hscap, %ho⟩
    rw (occs := .pos [2]) [method_unfold]
    wp_auto
    have cut := trunc out out os os none u (by simp [sameInput]) (fun _ => ho.1) bound
    simp only [operand] at cut
    wp_apply cut $$ [$Ho $Hoc] as %v ⟨%vws, Hv, Hvc, Hbo, -, %hv⟩
    unfold G
    iunfold tablePair at HG
    icases HG with ⟨HA, Ht, Hl, Hbs, Hm, Hbd, Hh⟩
    have hw : 0 ≤ sint.Z ts[i].len ∧ sint.Z ts[i].len ≤ sint.Z ts[i].cap :=
      ⟨hd.2.1, by rw [hd.1]; omega⟩
    ihave Hbd := backing.trans ts[i] dst out hw $$ [$Hbd $Hback]
    ihave Hbd := backing.trans ts[i] out v hw $$ [$Hbd $Hbo]
    have hsq : natValue vws = X^i % M := by
      have hs' := source.2
      have hvcd : natValue vws = natValue os % M := hv.2
      rw [hvcd, ho.2, hs', ← Int.mul_emod, ← Int.pow_add, show j+j = i by unfold j i; word]
    ihave Hsrc : entry powers_ptr X M i j (ts.take i)[j] $$ [Hps Hbs Hsrc Hscap]
    · unfold entry; iexists src, ss; iframe; ipureintro; exact hs
    ihave Hlo : entries powers_ptr X M i 0 (ts.take i) $$ [Hl Hsrc Hm]
    · rw [entries.split _ _ _ _ j _ hj]; iframe
    have hi1 : i+1 < ts.length := by unfold i; word
    rw [List.drop_eq_getElem_cons hi1, entries_cons]
    icases Hh with ⟨Hd1, Hh⟩
    iunfold entry at Hd1
    icases Hd1 with ⟨%dst1, %ds1, Hpd1, Hbd1, Hdst1, Hdcap1, %hd1⟩
    rw (occs := .pos [2]) [method_unfold]
    wp_auto
    let F := adjacent A t vs powers_ptr X M i ts hi hi1 dst1 v
    ihave HF : F $$ [HA Ht Hlo Hbd Hbd1 Hh]
    · unfold F adjacent; iframe
    have cv := adjacent.cover frame vs powers_ptr X M i hi hi1 dst1 v vws hd1.1 hd.1
    wp_apply prod p c F dst1 v x ds1 vws xs (DFrac.own 1) dx (fun w => (cv w).extra x xs dx)
      hv.1 (small _ hsq)
      $$ [$Htop $HF $Hdst1 $Hdcap1 $Hv $Hvc $Hx $Hxc]
      as %res ⟨%us, Htop, HF, Hback, Hu, Huc, Hv, Hvc, Hx, Hxc, %hv'⟩
    rw (occs := .pos [2]) [method_unfold]
    wp_auto
    have cut := trunc res res us us none u (by simp [sameInput]) (fun _ => hv'.1) bound
    simp only [operand] at cut
    wp_apply cut $$ [$Hu $Huc] as %v1 ⟨%vws1, Hv1, Hvc1, Hbo, -, %hv1⟩
    unfold F
    iunfold adjacent at HF
    icases HF with ⟨HA, Ht, Hlo, Hbd, Hbd1, Hh⟩
    have hw1 : 0 ≤ sint.Z ts[i+1].len ∧ sint.Z ts[i+1].len ≤ sint.Z ts[i+1].cap :=
      ⟨hd1.2.1, by rw [hd1.1]; omega⟩
    ihave Hbd1 := backing.trans ts[i+1] dst1 res hw1 $$ [$Hbd1 $Hback]
    ihave Hbd1 := backing.trans ts[i+1] res v1 hw1 $$ [$Hbd1 $Hbo]
    have hmul : natValue vws1 = X^(i+1) % M := by
      have hvcd : natValue vws1 = natValue us % M := hv1.2
      rw [hvcd, hv'.2, hsq, Int.pow_succ, Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
    ihave Hdst := entry.write powers_ptr X M i ts[i] v vws hd.1 hd.2.1 hv.1 hsq
      $$ [$Hpd $Hbd $Hv $Hvc]
    ihave Hdst1 := entry.write powers_ptr X M (i+1) ts[i+1] v1 vws1 hd1.1 hd1.2.1 hv1.1 hmul
      $$ [$Hpd1 $Hbd1 $Hv1 $Hvc1]
    ihave HE : entries powers_ptr X M (i+2) 0 ts $$ [Hlo Hdst Hdst1 Hh]
    · rw [entries.pair _ _ _ _ _ hi hi1]; iframe
    wp_for_post
    iframe
    iexists (k+W64 2)
    rw [show sint.nat (k+W64 2) = i+2 by unfold i; word]
    iframe
    ipureintro; word
  rw [decide_eq_false step, ite_eq_right (by decide), ite_eq_right (by decide)]
  rw [show sint.nat k = 16 by word]
  wp_auto
  let top := (u-W64 2) / W64 64
  let bits := u-W64 1 &&& W64 63
  let mask := if bits = W64 0 then ~~~(W64 0) else (W64 1 <<< bits) - W64 1
  have hu2 : 2 ≤ u.toNat := by word
  have htop : top.toNat = (u.toNat-2)/64 ∧ sint.Z top = top.toNat := by unfold top; word
  have hbits : bits = W64 (((u.toNat - 1 : Nat) : _root_.Int) % 64) := by
    apply BitVec.eq_of_toNat_eq
    unfold bits
    rw [BitVec.toNat_and, show (W64 63).toNat = 2^6-1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    word
  wp_bind (If _ _ _)
  iapply (wp_wand (Φ := fun ret => iprop(⌜ret = executeVal⌝ ∗ mmask_ptr ↦ mask))) $$ [mmask mbits]
  · unfold mask bits
    wp_if_destruct
    · rw [ite_eq_left (by assumption)]; iframe
    rw [ite_eq_right (by assumption)]; iframe
  iintro %ret ⟨%hex, mmask⟩
  subst ret
  wp_auto
  let words := reducedWords ys top.toNat mask
  have lw : words.length = Min.min ys.length (top.toNat+1) := reducedWords_length _ _ _
  let start := if sint.Z top < sint.Z (y.len - W64 1) then top else y.len - W64 1
  wp_bind (If _ _ _)
  iapply (wp_wand (Φ := fun ret => iprop(⌜ret = executeVal⌝ ∗ i_ptr ↦ start ∗ mtop_ptr ↦ top)))
    $$ [i mtop]
  · unfold start top
    wp_if_destruct
    · rw [ite_eq_left (by assumption)]; iframe
    rw [ite_eq_right (by assumption)]; iframe
  iintro %ret ⟨%hex, i, mtop⟩
  subst ret
  wp_auto
  rw (occs := .pos [2]) [method_unfold]
  wp_auto
  wp_apply setWord s ws (W64 1) $$ [$Hs $Hsc] as %z0 ⟨Hz, Hzc, -⟩
  have firstWord : sint.Z start + 1 = words.length := by unfold start; split <;> word
  have tc := ht.2.trans ht.1.symm
  have tw : 0 ≤ sint.Z t.len := by rw [ht.1]; exact hc.1
  let pair := windowPair (GF := GF) z_ptr zz_ptr t X M
  ihave HI : (∃ (idx : w64) (adv : Bool),
      "i" ∷ i_ptr ↦ idx ∗ "y" ∷ y_ptr ↦ y ∗ "Hy" ∷ y ↦*{dy} ys ∗ "advance" ∷ advance_ptr ↦ adv ∗
      "mtop" ∷ mtop_ptr ↦ top ∗ "mmask" ∷ mmask_ptr ↦ mask ∗ "stk" ∷ stk_ptr ↦ p ∗
      "logM" ∷ logM_ptr ↦ u ∗ "Htop" ∷ stackAfter p c ∗ "HA" ∷ A ∗
      "HE" ∷ entries powers_ptr X M 16 0 ts ∗
      "HP" ∷ pair true (natValue (words.drop (sint.Z idx + 1).toNat)).toNat ∗
      "%hi" ∷ ⌜-1 ≤ sint.Z idx ∧ sint.Z idx < words.length ∧
        (adv = false → sint.Z idx + 1 = words.length)⌝ : IProp GF)
      $$ [i y Hy advance mtop mmask stk logM Htop HA HE z zz Ht Hz Hzc]
  · iexists start, false
    iframe i y Hy advance mtop mmask stk logM Htop HA HE
    isplitl
    · unfold pair windowPair
      iexists z0, t, [W64 1], vs
      iframe
      isplitr
      · unfold pairBacking backing
        ileft; ipureintro; exact slice_slice_trivial (V := w64) _
      isplitr
      · iapply ownSliceCap_empty t tc.symm tw
      ipureintro
      rw [firstWord, Int.toNat_natCast, List.drop_length, show (natValue []).toNat = 0 from rfl,
        Int.pow_zero, Int.emod_eq_of_lt (by decide) hm]
      exact ⟨by simp [natNormalized], rfl⟩
    ipureintro; omega
  wp_for HI
  by_cases more : sint.Z (W64 0) ≤ sint.Z idx
  · rw [decide_eq_true more, ite_eq_left rfl]
    wp_auto
    have inRange : 0 ≤ sint.Z idx ∧ sint.Z idx < sint.Z y.len := by word
    have hidx : sint.nat idx < words.length := by word
    have iy : sint.nat idx < ys.length := by omega
    rw [ite_eq_left inRange]
    wp_apply wp_load_slice_index y (sint.Z idx) ys dy ys[sint.nat idx] inRange.1 $$ [Hy] as Hy
    · iframe; ipureintro; exact List.getElem?_eq_getElem iy
    let digit := words[sint.nat idx]
    have read : digit = if idx = top then ys[sint.nat idx] &&& mask else ys[sint.nat idx] := by
      unfold digit words
      rw [reducedWords_read ys _ _ _ _ iy]
      have eq : sint.nat idx = top.toNat ↔ idx = top := by word
      simp only [eq]
    wp_bind (If _ _ _)
    iapply (wp_wand (Φ := fun ret => iprop(⌜ret = executeVal⌝ ∗ yi_ptr ↦ digit ∗ mmask_ptr ↦ mask)))
      $$ [yi mmask]
    · rw [read]
      by_cases h : idx = top
      · rw [decide_eq_true h, ite_eq_left h]; wp_auto; iframe; ipureintro; rfl
      rw [decide_eq_false h, ite_eq_right h]; wp_auto; iframe; ipureintro; rfl
    iintro %ret ⟨%hr, yi, mmask⟩
    subst ret
    clear read
    wp_auto
    let high := (natValue (words.drop (sint.Z idx + 1).toNat)).toNat
    let even := fun j : w64 => decide (j.toNat % 8 = 0)
    ihave HJ : (∃ (j v : w64) (ad : Bool) (e : Nat),
        "j" ∷ j_ptr ↦ j ∗ "yi" ∷ yi_ptr ↦ v ∗ "advance" ∷ advance_ptr ↦ ad ∗
        "stk" ∷ stk_ptr ↦ p ∗ "logM" ∷ logM_ptr ↦ u ∗ "Htop" ∷ stackAfter p c ∗ "HA" ∷ A ∗
        "HE" ∷ entries powers_ptr X M 16 0 ts ∗ "HP" ∷ pair (even j) e ∗
        "%hw" ∷ ⌜ExpWindow high digit j v e⌝ ∗ "%ha" ∷ ⌜ad = false → e = 0 ∧ j = W64 0⌝ : IProp GF)
        $$ [j yi advance stk logM Htop HA HE HP]
    · iexists (W64 0), digit, adv, high
      rw [show even (W64 0) = true from rfl]
      unfold high
      iframe
      ipureintro; refine ⟨ExpWindow.start _ _, ?_⟩
      intro he
      rw [hi.2.2 he, Int.toNat_natCast, List.drop_length]; exact ⟨rfl, rfl⟩
    wp_for HJ
    have hj := hw.bound
    by_cases next : sint.Z j < sint.Z (W64 64)
    · rw [decide_eq_true next, ite_eq_left (by decide)]
      wp_auto
      wp_bind (If _ _ _)
      iapply (wp_wand (Φ := fun ret => iprop(⌜ret = executeVal⌝ ∗ stk_ptr ↦ p ∗ logM_ptr ↦ u ∗
          stackAfter p c ∗ A ∗ entries powers_ptr X M 16 0 ts ∗ pair (even j) (e*16))))
          $$ [stk logM Htop HA HE HP]
      · unfold pair windowPair
        icases HP with ⟨%acc, %tmp, %accs, %tmps, z, zz, Hb, Htmp, Htmpc, Hacc, Haccc, %hacc⟩
        cases ad
        · wp_auto
          rw [(ha rfl).1, Nat.zero_mul]
          rw [(ha rfl).1] at hacc
          iframe stk logM Htop HA HE
          isplitr
          · ipureintro; rfl
          iexists acc, tmp, accs, tmps
          iframe; ipureintro; exact hacc
        · wp_auto
          wp_method_call
          wp_auto
          wp_apply wp_windowSquare sqr frame p powers_ptr X M (even j) tmp acc tmps accs tc tw (e) hacc.2
            hacc.1 (small _ hacc.2)
            $$ [$Htop $HA $HE $Hb $Htmp $Htmpc $Hacc $Haccc]
            as %out ⟨%os, Htop, HA, HE, Hb, Ho, Hoc, Hacc, Haccc, %ho⟩
          wp_method_call
          wp_auto
          wp_apply wp_windowTrunc trunc t (!(even j)) acc out os u tc tw bound X ((e)*2) ho
            $$ [$Hb $Ho $Hoc] as %v1 ⟨%v1s, Hb, Hv1, Hv1c, %hv1⟩
          wp_method_call
          wp_auto
          wp_apply wp_windowSquare sqr frame p powers_ptr X M (!(even j)) acc v1 accs v1s tc tw (e*2) hv1.2
            hv1.1 (small _ hv1.2)
            $$ [$Htop $HA $HE $Hb $Hacc $Haccc $Hv1 $Hv1c]
            as %out ⟨%os, Htop, HA, HE, Hb, Ho, Hoc, Hv1, Hv1c, %ho⟩
          wp_method_call
          wp_auto
          wp_apply wp_windowTrunc trunc t (!(!(even j))) v1 out os u tc tw bound X ((e*2)*2) ho
            $$ [$Hb $Ho $Hoc] as %v2 ⟨%v2s, Hb, Hv2, Hv2c, %hv2⟩
          simp only [Bool.not_not]
          wp_method_call
          wp_auto
          wp_apply wp_windowSquare sqr frame p powers_ptr X M (even j) v1 v2 v1s v2s tc tw (e*2*2) hv2.2
            hv2.1 (small _ hv2.2)
            $$ [$Htop $HA $HE $Hb $Hv1 $Hv1c $Hv2 $Hv2c]
            as %out ⟨%os, Htop, HA, HE, Hb, Ho, Hoc, Hv2, Hv2c, %ho⟩
          wp_method_call
          wp_auto
          wp_apply wp_windowTrunc trunc t (!(even j)) v2 out os u tc tw bound X ((e*2*2)*2) ho
            $$ [$Hb $Ho $Hoc] as %v3 ⟨%v3s, Hb, Hv3, Hv3c, %hv3⟩
          wp_method_call
          wp_auto
          wp_apply wp_windowSquare sqr frame p powers_ptr X M (!(even j)) v2 v3 v2s v3s tc tw (e*2*2*2) hv3.2
            hv3.1 (small _ hv3.2)
            $$ [$Htop $HA $HE $Hb $Hv2 $Hv2c $Hv3 $Hv3c]
            as %out ⟨%os, Htop, HA, HE, Hb, Ho, Hoc, Hv3, Hv3c, %ho⟩
          wp_method_call
          wp_auto
          wp_apply wp_windowTrunc trunc t (!(!(even j))) v3 out os u tc tw bound X ((e*2*2*2)*2) ho
            $$ [$Hb $Ho $Hoc] as %v4 ⟨%v4s, Hb, Hv4, Hv4c, %hv4⟩
          rw [show e*16 = e*2*2*2*2 by omega]
          iframe stk logM Htop HA HE
          isplitr
          · ipureintro; rfl
          iexists v4, v3, v4s, v3s
          simp only [Bool.not_not]
          iframe; ipureintro; exact hv4
      iintro %ret ⟨%hr, stk, logM, Htop, HA, HE, HP⟩
      subst ret
      unfold pair windowPair
      icases HP with ⟨%acc, %tmp, %accs, %tmps, z, zz, Hb, Htmp, Htmpc, Hacc, Haccc, %hacc⟩
      wp_auto
      have hv := digit_lt v
      have ev : sint.Z (v >>> W64 60) = (windowDigit v : _root_.Int) := by
        unfold windowDigit at *
        word
      have hv' : windowDigit v < ts.length := by omega
      rw [ite_eq_left (by omega), ev, entries.split powers_ptr X M 16 _ ts hv']
      icases HE with ⟨Hl, He, Hh⟩
      iunfold entry at He
      icases He with ⟨%f, %fs, Hpf, Hbf, Hf, Hfc, %hf⟩
      wp_auto
      rw (occs := .pos [2]) [method_unfold]
      wp_auto
      wp_apply wp_windowProduct prod frame p powers_ptr X M (even j) tmp acc f tmps accs fs tc tw
        (e*16) hacc.2 hacc.1 (small _ hacc.2) (windowDigit v) hv' hf.1 (hf.2.2 hv).2
        $$ [$Htop $HA $Hl $Hbf $Hh $Hb $Htmp $Htmpc $Hacc $Haccc $Hf $Hfc]
        as %out ⟨%os, Htop, HA, Hl, Hbf, Hh, Hb, Ho, Hoc, Hacc, Haccc, Hf, Hfc, %ho⟩
      rw (occs := .pos [2]) [method_unfold]
      wp_auto
      wp_apply wp_windowTrunc trunc t (!(even j)) acc out os u tc tw bound X (e*16+windowDigit v) ho
        $$ [$Hb $Ho $Hoc] as %r ⟨%rs, Hb, Hr, Hrc, %hr⟩
      ihave He : entry powers_ptr X M 16 (windowDigit v) ts[windowDigit v] $$ [Hpf Hbf Hf Hfc]
      · unfold entry; iexists f, fs; iframe; ipureintro; exact hf
      ihave HE : entries powers_ptr X M 16 0 ts $$ [Hl He Hh]
      · rw [entries.split _ _ _ _ _ ts hv']; iframe
      have toggle : even (j+W64 4) = !(even j) := by
        have := hw.multiple
        unfold even
        by_cases h : j.toNat % 8 = 0
        · rw [decide_eq_true h, decide_eq_false (by word)]; rfl
        rw [decide_eq_false h, decide_eq_true (by word)]; rfl
      wp_for_post
      iframe
      iexists (j+W64 4), (v <<< W64 4), true, (e*16 + windowDigit v)
      rw [toggle]
      rw [← entries.split powers_ptr X M 16 _ ts hv']
      iframe j yi advance stk logM Htop HA HE
      isplitl
      · iexists r, acc, rs, accs
        iframe; ipureintro; exact hr
      ipureintro; exact ⟨hw.step (by word), by simp⟩
    rw [decide_eq_false next, ite_eq_right (by decide), ite_eq_right (by decide)]
    have he : e = (natValue (words.drop (sint.nat idx))).toNat := by
      rw [List.drop_eq_getElem_cons hidx, exponent_cons, hw.finish (by word)]
      unfold high digit
      rw [show (sint.Z idx + 1).toNat = sint.nat idx + 1 by word]
    have heven : even j = true := by unfold even; rw [show j.toNat = 64 by word]; rfl
    rw [heven, he]
    have ad' : ad = true := by
      cases ad with
      | true => rfl
      | false => have h := (ha rfl).2; word
    wp_for_post
    iframe
    iexists (idx-W64 1), ad
    rw [show (sint.Z (idx-W64 1)+1).toNat = sint.nat idx by word]
    iframe
    ipureintro
    rw [show sint.Z (idx-W64 1) = sint.Z idx-1 by word]
    exact ⟨by omega, by omega, by simp [ad']⟩
  rw [decide_eq_false more, ite_eq_right (by decide), ite_eq_right (by decide)]

  have hend : (sint.Z idx + 1).toNat = 0 := by word
  rw [hend, List.drop_zero]
  unfold pair windowPair
  icases HP with ⟨%acc, %tmp, %accs, %tmps, z, zz, Hb, Htmp, Htmpc, Hacc, Haccc, %hacc⟩
  wp_auto
  rw (occs := .pos [2]) [method_unfold]
  wp_auto
  wp_apply wp_norm_owned norm acc accs $$ [$Hacc $Haccc] as %ans ⟨%rs, Hr, Hrc, %hr⟩
  simp only [pairBacking, ↓reduceIte]
  icases backing.recover t tmp tmps ⟨tw, by rw [tc]; omega⟩ $$ [$Hb $Htmp $Htmpc] with ⟨%tmpws, Ht, -⟩
  ihave Hrest := entries.release powers_ptr X M 16 0 ts $$ HE
  ihave Hall : storage (t::ts) $$ [Ht Hrest]
  · unfold storage; iapply BigSepL.bigSepL_cons.2
    iframe Hrest; iexists tmpws; iframe
  icases frame.release $$ [$HA $Hall] with ⟨Hrel, Hbase⟩
  wp_apply wp_release restore p a c $$ [$Htop $Hrel] as Hp
  ihave Hp := stackAfter.close p a base sn hsn $$ [$Hp $Hbase]
  iapply HΦ; iexists rs; iframe
  ipureintro
  refine ⟨hr.2.2.1, hr.2.2.2.trans (hacc.2.trans ?_)⟩
  have hmask : mask = if (u.toNat-1)%64 = 0 then ~~~(W64 0)
      else (W64 1 <<< W64 (((u.toNat - 1 : Nat) : _root_.Int) % 64)) - W64 1 := by
    unfold mask
    rw [hbits]
    have eq : W64 (((u.toNat - 1 : Nat) : _root_.Int) % 64) = W64 0 ↔ (u.toNat-1)%64 = 0 := by word
    simp only [eq]
  have hred : natValue words = natValue ys % 2^(u.toNat-1) :=
    reducedWords_mod ys _ _ _ (by omega) (by omega) hmask
  have hcast : (natValue words).toNat = (natValue ys).toNat % 2^(u.toNat-1) := by
    apply Int.ofNat_inj.mp
    rw [Int.toNat_of_nonneg (natValue_nonneg _), hred, Int.natCast_emod, Int.natCast_pow,
      Int.toNat_of_nonneg (natValue_nonneg _)]
    rfl
  have red := reduce_odd_power X odd (u.toNat-1) (natValue ys).toNat
  rw [Nat.sub_add_cancel hu] at red
  rw [hcast]
  exact red.symm

end Perennial.math.big
