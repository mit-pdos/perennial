/- Rounding the temporary Float to the binary64 significand. -/
module

public import Perennial.Spec.math.big.Float__round

public import Perennial.Proof.math.big.CompactMantissa
public import Perennial.Spec.math.big.nat__bit
public import Perennial.Spec.math.big.nat__sticky
public import Perennial.Spec.math.big.makeAcc
public import Perennial.Spec.math.big.addVW
public import Perennial.Spec.math.big.rshVU

@[expose] public section

noncomputable section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : math.big.Assumptions]

set_option maxHeartbeats 16000000 in
theorem wp_roundSignificand
    (bit : nat.bit.spec (GF := GF) (hG := hG))
    (sticky : nat.sticky.spec (GF := GF) (hG := hG))
    (acc : makeAcc.spec (GF := GF) (hG := hG))
    (add : addVW.spec (GF := GF) (hG := hG))
    (shr : rshVU.spec (GF := GF) (hG := hG)) :
    roundSignificand (GF := GF) (hG := hG) := fun z a ws norm pos size form mode prec bound => by
  wp_start as ⟨Hz,Hm,Hc⟩
  ihave %len := ownSlice_len $$ Hm
  ihave %wf := ownSlice_wf $$ Hm
  wp_auto
  unfold Exact finite
  wp_auto
  rw [decide_eq_true form]; wp_auto
  rw [prec,decide_eq_false (by word)]; wp_auto
  wp_method_call; wp_auto
  let m := W32 (sint.Z a.mant'.len)
  let r := W64 (uint.Z (m * W32 64 - W32 53 - W32 1))
  have hr : r.toNat = 64*ws.length-54 := by unfold r m; word
  wp_apply bit a.mant' ws _ r $$ [$Hm] as Hm
  let b := roundingBits ws
  have guard : W64 (bitAt (natValue ws) r.toNat) &&& W64 1 = b.guard := by
    rw [hr]; unfold b roundingBits bitAt; dsimp only
    generalize natValue ws / 2^(64*ws.length-54) = y
    have hy : y % 2 = 0 ∨ y % 2 = 1 := by omega
    rcases hy with h|h <;> rw [h] <;> decide
  rw [guard]
  wp_bind (If (Val _) _ _)
  iapply (wp_wand (Φ := fun ret => iprop(⌜ret = #true⌝ ∗ z_ptr ↦ z ∗
    z ↦ {a with prec' := W32 53, acc' := W8 0}))) $$ [Hz z]
  · by_cases zero : b.guard = W64 0
    · rw [decide_eq_true zero]; wp_auto; iframe; ipureintro; rfl
    rw [decide_eq_false zero]; unfold ToNearestEven; wp_auto
    rw [decide_eq_true mode]; iframe; ipureintro; rfl
  iintro %ret ⟨%eq,z,Hz⟩; subst ret; wp_auto
  wp_method_call; wp_auto
  wp_apply sticky a.mant' ws _ r norm $$ [$Hm] as Hm
  have stick : W64 (if natValue ws % 2^r.toNat = 0 then 0 else 1) &&& W64 1 = b.sticky := by
    rw [hr]; unfold b roundingBits; dsimp only; split <;> decide
  rw [stick]
  rw [show (W32 53 + W32 63)/W32 64 = W32 1 by decide]
  wp_bind (If _ _ _)
  iapply (wp_wand (Φ := fun ret => iprop(⌜ret = executeVal⌝ ∗ z_ptr ↦ z ∗ n_ptr ↦ W32 1 ∗
    ∃ t : GoSlice, z ↦ { a with prec' := W32 53, acc' := W8 0, mant' := t } ∗ t ↦* [b.high])))
    $$ [z Hz n m Hm Hc]
  · by_cases multi : uint.Z (W32 1) < uint.Z m
    case neg =>
      rw [decide_eq_false multi]; wp_auto
      have one : ws.length = 1 := by unfold m at multi; word
      have single : ws = [b.high] := by
        change ws = [wordAt ws (ws.length-1)]
        rw [one,wordAt_eq _ _ (by omega)]
        cases ws with
        | nil => contradiction
        | cons v vs =>
          have hv : vs = [] := List.eq_nil_of_length_eq_zero (by rw [List.length_cons] at one; omega)
          subst vs; rfl
      rw (occs := .pos [1]) [single]
      iframe; ipureintro; rfl
    rw [decide_eq_true multi]; wp_auto
    let k := W64 (uint.Z (m - W32 1))
    have km : k.toNat+1 = ws.length := by unfold k m; word
    rw [ite_eq_left (by word)]
    wp_apply wp_moveTop a.mant' ws k km (by omega) $$ [$Hm] as %nr Hm
    rw [ite_eq_left (by word)]; wp_auto
    icases ownSlice_slice_with_cap (W64 0) (W64 (uint.Z (W32 1))) a.mant'
      (wordAt ws (ws.length-1)::ws.drop 1) ⟨by decide,by decide,by word⟩ $$ [$Hm $Hc] with ⟨-,Ht,-⟩
    simp only [subslice,show sint.nat (W64 (uint.Z (W32 1))) = 1 by decide,List.take_succ_cons,
      List.take_zero,show sint.nat (W64 0) = 0 by decide,List.drop_zero]
    rw [show wordAt ws (ws.length-1) = b.high by rfl]
    iframe
  iintro %ret ⟨%eq,z,n,%t,Hz,Ht⟩
  subst ret
  wp_auto
  ihave %lt := ownSlice_len $$ Ht
  rw [List.length_singleton] at lt
  have index : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z t.len := by word
  rw [show W64 1 <<< W64 (uint.Z (W32 1 * W32 64 - W32 53)) = W64 2048 by decide]
  let overflow := b.carry ∧ a.exp' = W32 (2^31-1)
  let value := if b.carry then
      (b.high + W64 2048) >>> W64 1 ||| W64 (2^63)
    else if b.up then b.high + W64 2048 else b.high
  let finalExp := if b.carry then a.exp' + W32 1 else a.exp'
  wp_bind (If _ _ _)
  iapply (wp_wand (Φ := fun ret => iprop(
    (⌜ret = returnVal #()⌝ ∗ roundedFloat z b a.exp' a.neg') ∨
    (⌜ret = executeVal ∧ ¬overflow⌝ ∗ z_ptr ↦ z ∗ lsb_ptr ↦ W64 2048 ∗
      z ↦ Float.mk (W32 53) a.mode' (b.accuracy a.neg') a.form' a.neg' t finalExp ∗ t ↦* [value]))))
    $$ [Hz z n lsb rbit sbit Ht]
  · by_cases exactCase : b.guard ||| b.sticky = W64 0
    · rw [decide_eq_true exactCase]; wp_auto
      have g : b.guard = W64 0 := by
        have : b.guard.toNat ≤ b.guard.toNat ||| b.sticky.toNat := Nat.left_le_or
        rw [← BitVec.toNat_or,exactCase] at this
        word
      have no : b.up = false := by simp [RoundingBits.up,g]
      iright
      simp only [value,finalExp,overflow,RoundingBits.accuracy,RoundingBits.carry,exactCase,no,
        Bool.false_eq_true,_root_.false_and,decide_false,↓reduceIte,not_false_eq_true,_root_.and_true]
      iframe
    rw [decide_eq_false exactCase]; wp_auto
    rw [mode]; wp_auto
    wp_bind (If (Val _) _ _)
    iapply (wp_wand (Φ := fun ret => iprop(⌜ret = #b.up⌝ ∗ z_ptr ↦ z ∗ lsb_ptr ↦ W64 2048 ∗
      z ↦ Float.mk (W32 53) (W8 0) (W8 0) a.form' a.neg' t a.exp' ∗ t ↦* [b.high])))
      $$ [Hz z sbit lsb Ht]
    · by_cases g : b.guard = W64 0
      · rw [decide_eq_true g]; wp_auto; iframe; ipureintro; simp [RoundingBits.up,g]
      rw [decide_eq_false g]; wp_auto
      by_cases st : b.sticky = W64 0
      case neg =>
        rw [decide_eq_false st]; wp_auto; iframe; ipureintro; rw [RoundingBits.up,decide_eq_true ⟨g,.inl st⟩]
      rw [decide_eq_true st]; wp_auto
      rw [ite_eq_left index]
      wp_apply wp_load_slice_index t (sint.Z (W64 0)) [b.high] _ b.high index.1 $$ [Ht] as Ht
      · iframe; ipureintro; rfl
      iframe; ipureintro; simp only [RoundingBits.up,ne_eq,g,st,not_false_eq_true,_root_.true_and,not_true_eq_false,_root_.false_or,decide_not]
    iintro %ret ⟨%eq,z,lsb,Hz,Ht⟩; subst ret
    wp_auto
    wp_apply acc

    have he : (if (!decide (b.up = a.neg')) = true then W8 1 else W8 (-1)) = b.accuracy a.neg' := by
      rw [RoundingBits.accuracy,ite_eq_right exactCase]
      cases b.up <;> cases a.neg' <;> rfl
    rw [he]
    dsimp only
    by_cases up : b.up = true
    case neg =>
      have down := Bool.eq_false_iff.mpr up
      rw [down]; wp_auto
      iright
      simp only [overflow,value,finalExp,RoundingBits.carry,down,Bool.false_eq_true,
        _root_.false_and,decide_false,↓reduceIte,not_false_eq_true,_root_.and_true]
      iframe
    rw [up]; wp_auto
    have inc := add t t (W64 2048) [b.high] [b.high] (DFrac.own 1) rfl (fun _ => rfl)
    simp only [otherWords,↓reduceIte] at inc
    wp_apply inc $$ [$Ht] as %c ⟨%rs,Ht,-,%hc⟩
    ihave %lr := ownSlice_len $$ Ht
    obtain ⟨u,rfl⟩ := List.length_eq_one_iff.mp (show rs.length = 1 by omega)
    obtain ⟨hc,eq⟩ := hc
    specialize hc (by simp)
    simp only [natValue,Int.mul_zero,Int.add_zero,List.length_singleton,radix,Int.pow_one] at eq
    have result : u = b.high + W64 2048 := by word
    subst u
    by_cases cg : c = W64 0
    · rw [decide_eq_true cg]; wp_auto
      have no : b.carry = false := by
        rw [RoundingBits.carry,decide_eq_false (by intro hh; have := hh.2; word)]
      iright
      simp only [overflow,value,finalExp,no,up,Bool.false_eq_true,
        _root_.false_and,↓reduceIte,not_false_eq_true,_root_.and_true]
      iframe
    have carry : b.carry = true := by
      rw [RoundingBits.carry,decide_eq_true ⟨up,by word⟩]
    rw [decide_eq_false cg]; wp_auto
    wp_if_destruct
    · unfold inf; wp_auto
      have over : a.exp' = W32 (2^31-1) := by word
      ileft
      unfold roundedFloat
      iframe
      rw [ite_eq_left (show b.carry ∧ a.exp' = W32 (2^31-1) from ⟨carry,over⟩)]
      isplitr; · ipureintro; rfl
      isplitr; · ipureintro; exact ⟨rfl,rfl⟩
      ipureintro; rfl
    have no : ¬overflow := fun h => by have := h.2; word
    wp_apply shr t t slice.nil [b.high + W64 2048] [b.high + W64 2048] [] (DFrac.own 1)
      (W64 1) rfl rfl (Nat.zero_lt_succ _) (by decide)
      (fun i w hi => .inl ⟨i,Nat.le_refl _,hi,rfl⟩) $$ [$Ht] as %c' ⟨%rs,Ht,-,%half⟩
    · iapply ownSlice_nil
    ihave %lr := ownSlice_len $$ Ht
    obtain ⟨u,rfl⟩ := List.length_eq_one_iff.mp (show rs.length = 1 by omega)
    simp only [natValue,Int.mul_zero,Int.add_zero,show (W64 1).toNat = 1 by decide,Int.pow_one] at half
    have result : u = (b.high + W64 2048) >>> W64 1 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.ushiftRight_eq',BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,
        show (W64 1).toNat = 1 by decide,Nat.pow_one]
      unfold uint.Z at half; omega
    subst u

    let y := (b.high + W64 2048) >>> W64 1
    have idx : 0 ≤ sint.Z (W64 (uint.Z (W32 1 - W32 1))) ∧
        sint.Z (W64 (uint.Z (W32 1 - W32 1))) < sint.Z t.len := by word
    rw [ite_eq_left idx]; wp_auto
    rw [ite_eq_left idx]
    wp_apply wp_load_slice_index t (sint.Z (W64 (uint.Z (W32 1 - W32 1)))) [y] _ y idx.1
      $$ [Ht] as Ht
    · iframe; ipureintro; rfl
    wp_apply wp_store_slice_index t (sint.Z (W64 (uint.Z (W32 1 - W32 1)))) [y] (y ||| W64 (9223372036854775808))
      $$ [Ht] as Ht
    · iframe; ipureintro; simp
    iright
    rw [show value = y ||| W64 (9223372036854775808) by unfold value; rw [ite_eq_left carry]; rfl,
      show finalExp = a.exp' + W32 1 by unfold finalExp; rw [ite_eq_left carry]]
    iframe
    ipureintro; exact ⟨rfl,no⟩
  iintro %ret H
  icases H with (⟨%eq,H⟩ | ⟨%eq,z,lsb,Hz,Ht⟩)
  · subst ret; wp_auto; iapply HΦ; iexact H
  obtain ⟨eq,no⟩ := eq
  subst ret; wp_auto
  rw [ite_eq_left index]; wp_auto
  rw [ite_eq_left index]
  wp_apply wp_load_slice_index t (sint.Z (W64 0)) [value] _ value index.1 $$ [Ht] as Ht
  · iframe; ipureintro; rfl
  wp_auto
  have clean : value &&& ~~~(W64 2048 - W64 1) = b.word := by
    unfold value RoundingBits.word
    split
    next c =>
      have over := (of_decide_eq_true c).2
      let y := (b.high + W64 2048) >>> W64 1
      have small : y.toNat < 2^11 := by
        unfold y
        rw [BitVec.ushiftRight_eq',BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,
          show (W64 1).toNat = 1 by decide,Nat.pow_one]; word
      have keep : y &&& (W64 2048 - W64 1) = y := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_and,show (W64 2048-W64 1).toNat = 2^11-1 by decide,
          Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt small]
      have yz : y &&& ~~~(W64 2048 - W64 1) = 0#64 := by
        rw [← keep,BitVec.and_assoc,BitVec.and_not_self,show (0:w64) = 0#64 by rfl,BitVec.and_zero]
      rw [BitVec.and_or_distrib_right,yz,BitVec.zero_or]; decide
    rw [show W64 2048 - W64 1 = W64 2047 by decide]
  rw [clean]
  wp_apply wp_store_slice_index t (sint.Z (W64 0)) [value] b.word $$ [Ht] as Ht
  · iframe; ipureintro; simp
  iapply HΦ
  unfold roundedFloat
  iframe
  rw [ite_eq_right no]
  dsimp only
  rw [show roundingBits ws = b by rfl]
  iframe; isplitr
  · ipureintro; exact ⟨rfl,rfl⟩
  ipureintro; exact ⟨form,rfl⟩

end Perennial.math.big
