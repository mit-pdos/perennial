/-
The proof of `math/big.basicSqr`.
-/
module

public import Perennial.Spec.math.big.basicSqr
public import Perennial.Spec.math.big.basicMul
public import Perennial.Spec.math.big.stack__save
public import Perennial.Spec.math.big.stack__nat
public import Perennial.Spec.math.big.stack__restore
public import Perennial.Spec.math.big.mulWW
public import Perennial.Spec.math.big.addMulVVWW
public import Perennial.Spec.math.big.lshVU
public import Perennial.Spec.math.big.addVV
public import Perennial.Proof.math.big.Square

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : math.big.Assumptions]

theorem math.big.basicSqr.wp_proof
    (wp_basicMul : math.big.basicMul.spec (GF := GF) (hG := hG))
    (wp_save : math.big.stack.save.spec (GF := GF) (hG := hG))
    (wp_nat : math.big.stack.nat.spec (GF := GF) (hG := hG))
    (wp_restore : math.big.stack.restore.spec (GF := GF) (hG := hG))
    (wp_mulWW : math.big.mulWW.spec (GF := GF) (hG := hG))
    (wp_addMulVVWW : math.big.addMulVVWW.spec (GF := GF) (hG := hG))
    (wp_lshVU : math.big.lshVU.spec (GF := GF) (hG := hG))
    (wp_addVV : math.big.addVV.spec (GF := GF) (hG := hG)) :
    math.big.basicSqr.spec (GF := GF) (hG := hG) := fun p s F z x zs xs dq hl hp hcover => by
  wp_start as ⟨Hp, HF, Hz, Hx⟩
  icases big_of_init $$ Hpkg with ⟨-, -, #Hbasic, -, -⟩
  ihave %hz := ownSlice_len $$ Hz
  ihave %hx := ownSlice_len $$ Hx
  ihave %wz := ownSlice_wf $$ Hz
  ihave %wx := ownSlice_wf $$ Hx
  ihave %hb := words_bound $$ Hz
  unfold maxAddr at hb
  wp_apply wp_with_defer as %defer Hdefer
  wp_if_destruct
  · obtain ⟨d, e, rfl⟩ : ∃ d e : DFrac, dq = d • e := by
      cases dq with
      | own q => exact ⟨_, _, dfrac_own_half_half q⟩
      | discard => exact ⟨.discard, .discard, rfl⟩
      | ownDiscard q => exact ⟨.own q, .discard, rfl⟩
    icases ((ownSlice_dfractional x xs).dfractional d e).1 $$ Hx with ⟨Hx, Hy⟩
    wp_apply wp_basicMul z x x zs xs xs d e (by omega) hp $$ [$Hz $Hx $Hy]
      as ⟨%rs, Hz, Hx, Hy, %hr⟩
    iapply HΦ
    iexists rs
    iframe HF Hz
    isplitl [Hp]
    · unfold stackAfter; ileft; iexact Hp
    isplitl
    · iapply ((ownSlice_dfractional x xs).dfractional d e).2
      iframe
    ipureintro
    exact hr
  iunfold stackTop at Hp
  icases Hp with ⟨Hp, Hcap⟩
  wp_apply wp_save p s $$ Hp as Hp
  unfold covers at hcover
  icases hcover $$ [$HF $Hz $Hx] with ⟨%ws, Hs, Hframe⟩
  ihave Htop : (stackTop p s : IProp GF) $$ [Hp Hcap]
  · unfold stackTop; iframe
  wp_apply wp_nat p s ws (W64 2 * x.len) (by word) (by word) $$ [$Htop $Hs]
    as %t ⟨%ts, %b, Ht, -, %ht, Htop, Hs, Hextra⟩
  icases Hframe $$ Hs with ⟨HF, Hz, Hx⟩
  wp_apply wp_slice_clear $$ Ht as Ht
  have lx : xs.length = sint.nat x.len := hx.1
  have lz : zs.length = 2 * xs.length := by rw [hz.1, lx]; word
  have hx12 : 12 ≤ xs.length := by rw [lx]; word
  ihave %lt := ownSlice_len $$ Ht
  have lt' : ts.length = 2 * xs.length := by
    rw [List.length_replicate] at lt
    rw [lt.1, ht.1, lx]; word
  rw [ite_eq_left (by word)]
  wp_auto
  rw [ite_eq_left (by word)]
  wp_auto
  rw [ite_eq_left (by word)]
  wp_apply wp_load_slice_index x (sint.Z (W64 0)) xs dq xs[0] (by decide) $$ [Hx] as Hx
  · iframe; ipureintro; exact List.getElem?_eq_getElem hp
  rw [ite_eq_left (by word)]
  wp_apply wp_load_slice_index x (sint.Z (W64 0)) xs dq xs[0] (by decide) $$ [Hx] as Hx
  · iframe; ipureintro; exact List.getElem?_eq_getElem hp
  wp_apply wp_mulWW xs[0] xs[0] as %hi %lo %hprod
  wp_apply wp_store_slice_index z (sint.Z (W64 1)) zs hi $$ [Hz] as Hz
  · iframe; ipureintro; word
  wp_apply wp_store_slice_index z (sint.Z (W64 0)) _ lo $$ [Hz] as Hz
  · iframe; ipureintro; rw [List.length_set]; word
  have htl : sint.Z t.len = 2 * sint.Z x.len := by rw [ht.1]; word
  have htc : t.cap = t.len := ht.2.1.trans ht.1.symm
  -- z accumulates the diagonal, while t holds cross terms and two
  -- boundary zeros for the final one-bit shift.
  ihave HI : (∃ (j : w64) (ds cs : List w64),
      "i" ∷ i_ptr ↦ j ∗ "Hz" ∷ z ↦* ds ∗
      "Ht" ∷ t ↦* (cs ++ List.replicate (2 * (xs.length - sint.nat j)) (W64 0)) ∗
      "%Hj" ∷ ⌜1 ≤ sint.Z j ∧ sint.Z j ≤ sint.Z x.len ∧ ds.length = 2 * xs.length ∧
        cs.length = 2 * sint.nat j ∧ cs.head? = some (W64 0) ∧ cs.getLast? = some (W64 0) ∧
        natValue (ds.take (2 * sint.nat j)) + 2 * natValue cs =
          natValue (xs.take (sint.nat j)) * natValue (xs.take (sint.nat j))⌝ :
      IProp GF) $$ [i Hz Ht]
  · iexists W64 1, (zs.set 1 hi).set 0 lo, [W64 0, W64 0]
    rw [show sint.nat (W64 1) = 1 from rfl, lt', show zero_val w64 = W64 0 from rfl,
      show 2 * xs.length = 2 * (xs.length - 1) + 1 + 1 by omega,
      List.replicate_succ, List.replicate_succ]
    simp only [List.cons_append, List.nil_append]
    iframe
    ipureintro
    refine ⟨by decide, by word, by simp [lz]; omega, rfl, rfl, rfl, ?_⟩
    have h := square_store zs 0 hi lo xs[0] (by omega) hprod
    have hv := natValue_take_step xs 0 xs[0] (List.getElem?_eq_getElem hp)
    change natValue (xs.take 1) = 0 + 1 * uint.Z xs[0] at hv
    rw [hv, show natValue [W64 0, W64 0] = 0 from rfl]
    simpa [radix, natValue] using h
  wp_for HI
  wp_if_destruct
  · obtain ⟨hj, _, ld, lc, hfirst, _, heq⟩ := Hj
    let i := sint.nat j
    have hi : i < xs.length := by rw [lx]; unfold i; word
    have ip : 0 < i := by unfold i; word
    have hjx : 0 < sint.Z j ∧ sint.Z j < sint.Z x.len := ⟨by omega, Hif⟩
    have hd : xs[i]? = some xs[i] := List.getElem?_eq_getElem hi
    let k := W64 2 * j
    have hk : sint.nat k = 2*i := by unfold k i; word
    have hk' : sint.nat (k + W64 1) = 2*i+1 := by unfold k i; word
    have hb0 : 0 ≤ sint.Z k ∧ sint.Z k < sint.Z z.len := by unfold k; word
    have hb1 : 0 ≤ sint.Z (k + W64 1) ∧ sint.Z (k + W64 1) < sint.Z z.len := by unfold k; word
    rw [ite_eq_left (by omega)]
    wp_apply wp_load_slice_index x (sint.Z j) xs dq xs[i] (by omega) $$ [Hx] as Hx
    · iframe; ipureintro; exact hd
    rw [ite_eq_left hb1]
    wp_auto
    rw [ite_eq_left hb0]
    wp_auto
    wp_apply wp_mulWW xs[i] xs[i] as %h %l %hdig
    wp_apply wp_store_slice_index z (sint.Z (k + W64 1)) ds h $$ [Hz] as Hz
    · iframe; ipureintro; rw [ld, ← lz, hz.1]; unfold sint.nat; word
    wp_apply wp_store_slice_index z (sint.Z k) _ l $$ [Hz] as Hz
    · iframe; ipureintro; rw [List.length_set, ld, ← lz, hz.1]; unfold sint.nat; word
    have bmid : 0 ≤ sint.Z j ∧ sint.Z j ≤ sint.Z k ∧ sint.Z k ≤ sint.Z t.cap := by
      rw [htc]; unfold k; word
    rw [ite_eq_left bmid]
    wp_auto
    rw [ite_eq_left bmid]
    wp_auto
    rw [ite_eq_left (by word)]
    wp_auto
    let rem := List.replicate (2 * (xs.length - (i+1))) (W64 0)
    rw [show 2 * (xs.length - sint.nat j) = 2 * (xs.length - (i+1)) + 1 + 1 by omega,
      List.replicate_succ, List.replicate_succ]
    wp_apply wp_square_row wp_addMulVVWW t x cs (W64 0 :: W64 0 :: rem) xs dq j xs[i] hjx lc htl
      $$ [$Ht $Hx] as %c ⟨%out, Ht, Hx, %hv⟩
    rw [ite_eq_left (show 0 ≤ sint.Z k ∧ sint.Z k < sint.Z t.len by omega)]
    let pref := cs.take i ++ out
    have lp : pref.length = sint.nat k := by
      unfold pref
      rw [List.length_append, List.length_take, hv.1, hk]; omega
    wp_apply wp_store_slice_index t (sint.Z k) (pref ++ W64 0 :: W64 0 :: rem) c $$ [Ht] as Ht
    · iframe; ipureintro
      rw [List.length_append, lp, List.length_cons]
      unfold sint.nat sint.Z at *
      omega
    rw [List.set_append_right _ _ (Nat.le_of_eq lp), lp, Nat.sub_self, List.set_cons_zero]
    wp_for_post
    iframe
    iexists j + W64 1, (ds.set (2*i+1) h).set (2*i) l, pref ++ [c, W64 0]
    rw [show sint.nat (j + W64 1) = i+1 by unfold i; word,
      show (sint.Z (k + W64 1)).toNat = 2*i+1 from hk',
      show (sint.Z k).toNat = 2*i from hk,
      List.append_assoc pref [c, W64 0], List.cons_append, List.cons_append, List.nil_append]
    iframe
    ipureintro
    refine ⟨by word, by word, by simp [ld], by rw [List.length_append, lp, hk]; simp; omega,
      ?_, ?_, square_step xs ds cs out i h l xs[i] c (by omega) lc hv.1 hd hdig hv.2 heq⟩
    · simp only [pref, List.head?_append]
      rw [List.head?_take, ite_eq_right (by omega), hfirst]
      rfl
    · simp
  obtain ⟨_, hj, ld, lc, hfirst, hlast, heq⟩ := Hj
  have hj' : sint.nat j = xs.length := by rw [lx]; word
  rw [hj', Nat.sub_self, Nat.mul_zero, List.replicate_zero, List.append_nil]
  rw [hj', List.take_length, ← ld, List.take_length] at heq
  rw [hj'] at lc
  obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.mp hlast
  obtain ⟨b, mid, rfl⟩ := List.exists_cons_of_ne_nil
    (show ys ≠ [] by intro h; rw [h] at lc; simp at lc; omega)
  have hb0 : b = W64 0 := Option.some.inj hfirst
  subst b
  let k := W64 2 * x.len - W64 1
  let a := slice.slice t w64 (W64 0) (W64 1)
  let v := slice.slice t w64 (W64 1) k
  have lk : (W64 0 :: mid).length = sint.nat k := by
    rw [List.length_append, List.length_singleton, lx] at lc
    unfold k; word
  have lm : 0 < mid.length := by simp at lc; omega
  have bk : 0 ≤ sint.Z k ∧ sint.Z k < sint.Z t.len := by unfold k; word
  have bv : 0 ≤ sint.Z (W64 1) ∧ sint.Z (W64 1) ≤ sint.Z k ∧ sint.Z k ≤ sint.Z t.cap := by
    unfold k; word
  rw [ite_eq_left bv]
  wp_auto
  rw [ite_eq_left bv]
  wp_auto
  icases (ownSlice_split_all k t _ _ ⟨bk.1, by omega⟩).1 $$ Ht with ⟨Ht, Hlast⟩
  rw [← lk, List.take_left, List.drop_left]
  icases (ownSlice_split (W64 1) t _ _ (W64 0) k ⟨by decide, by decide, bv.2.1⟩).1 $$ Ht
    with ⟨Hfirst, Hmid⟩
  rw [show sint.nat (W64 1) - sint.nat (W64 0) = 1 from rfl, List.take_succ_cons,
    List.take_zero, List.drop_succ_cons, List.drop_zero]
  wp_apply wp_lshVU v v a mid mid [W64 0] _ (W64 1) rfl rfl lm (by decide)
    (fun i w h => .inl ⟨i, Nat.le_refl _, h, rfl⟩) $$ [$Hmid $Hfirst]
    as %c ⟨%out, Hmid, Hfirst, %hv⟩
  ihave %lo := ownSlice_len $$ Hmid
  have le : out.length = mid.length := by
    rw [lo.1]
    change sint.nat (k - W64 1) = _
    rw [List.length_cons] at lk
    word
  ihave Ht := join_window t (W64 1) k [W64 0] out [W64 0]
    ⟨bv.1, bv.2.1, by omega⟩ rfl (by rw [List.length_cons] at lk; simp [le]; omega)
    $$ [$Hfirst $Hmid $Hlast]
  rw [ite_eq_left bk]
  wp_apply wp_store_slice_index t (sint.Z k) _ c $$ [Ht] as Ht
  · iframe; ipureintro; rw [List.length_append, List.length_append, le]
    simp only [List.length_cons, List.length_nil] at lk ⊢
    word
  have lp : ([W64 0] ++ out).length = sint.nat k := by simp [le]; simpa using lk
  rw [List.set_append_right _ _ (Nat.le_of_eq lp), lp, Nat.sub_self,
    List.set_cons_zero, List.singleton_append]
  wp_auto
  let us := (W64 0 :: out) ++ [c]
  have lu : us.length = 2 * xs.length := by simpa [us, le] using lc
  ihave %hne := words_ne z t ds us (DFrac.own 1) (by omega) (by omega) $$ [$Hz $Ht]
  have h := wp_addVV z z t ds ds us (DFrac.own 1) (DFrac.own 1) rfl (by word)
    (fun _ => rfl) (fun h => absurd h hne)
  simp only [otherWords, ↓reduceIte, ite_eq_right hne] at h
  wp_apply h $$ [Hz Ht] as %f ⟨%rs, Hz, -, Ht, %hf⟩
  · iframe
  ihave %lr := ownSlice_len $$ Hz
  ihave Hb : (stackAfter p b : IProp GF) $$ [Htop]
  · unfold stackAfter; ileft; iexact Htop
  wp_apply wp_pop wp_restore p s b t us $$ [$Hb $Hextra $Ht] as Hp
  iapply HΦ
  iexists rs
  iframe
  ipureintro
  have hu : natValue us = 2 * natValue ((W64 0 :: mid) ++ [W64 0]) := by
    change natValue out + radix mid.length * uint.Z c = natValue mid * 2 ^ 1 at hv
    unfold us
    rw [natValue_snoc, natValue, List.length_cons, le, radix_succ, natValue_snoc, natValue,
      show uint.Z (W64 0) = 0 from rfl]
    grind
  have sum := hf.2
  rw [hu, heq, ld] at sum
  have len : rs.length = 2 * xs.length := by rw [lr.1, ← hz.1, lz]
  rw [← len] at sum
  exact no_carry rs f _ (by rw [len]; exact square_fits xs) sum

end proof

end Perennial
