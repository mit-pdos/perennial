/-
The proof of `math/big.nat.subMod2N`.
-/
module

public import Perennial.Spec.math.big.nat__subMod2N
public import Perennial.Proof.math.big.PaddedComplement
public import Perennial.Proof.math.big.ProductAlias
public import Perennial.Spec.math.big.nat__bitLen
public import Perennial.Spec.math.big.alias
public import Perennial.Spec.math.big.nat__trunc
public import Perennial.Spec.math.big.nat__cmp
public import Perennial.Spec.math.big.nat__sub
public import Perennial.Spec.math.big.nat__add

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

theorem math.big.nat.subMod2N.wp_proof
    (wp_bitLen : math.big.nat.bitLen.spec (GF := GF) (hG := hG))
    (wp_alias : math.big.alias.spec (GF := GF) (hG := hG))
    (wp_trunc : math.big.nat.trunc.spec (GF := GF) (hG := hG))
    (wp_cmp : math.big.nat.cmp.spec (GF := GF) (hG := hG))
    (wp_sub : math.big.nat.sub.spec (GF := GF) (hG := hG))
    (wp_add : math.big.nat.add.spec (GF := GF) (hG := hG)) :
    math.big.nat.subMod2N.spec (GF := GF) (hG := hG) := fun x y xs ys n nx ny hn hx => by
  wp_start as ⟨Hx, Hxc, Hy, Hyc⟩
  ihave %hxy := apart_owned x y xs ys _ $$ [$Hx $Hxc $Hy $Hyc]
  wp_auto
  wp_method_call
  wp_auto
  wp_apply wp_bitLen x xs _ nx $$ [$Hx] as %a ⟨Hx, %ha⟩
  have le := (bit_length_fits (natValue_nonneg xs) a n ha).mpr hx
  rw [decide_eq_false (show ¬ uint.Z n < uint.Z a by omega)]
  wp_auto
  wp_method_call
  wp_auto
  wp_apply wp_bitLen y ys _ ny $$ [$Hy] as %b ⟨Hy, %hb⟩
  have fit := bit_length_fits (natValue_nonneg ys) b n hb
  let M : _root_.Int := 2^n.toNat
  have hm : 0 < M := Int.pow_pos (by decide)
  wp_bind (If _ _ _)
  iapply (wp_wand (Φ := fun ret => iprop(⌜ret = executeVal⌝ ∗ z_ptr ↦ x ∗ n_ptr ↦ n ∗
      ∃ (r : GoSlice) (rs : List w64), y_ptr ↦ r ∗ r ↦* rs ∗ (r ↦* rs -∗ y ↦* ys) ∗
        ⌜natNormalized rs ∧ natValue rs = natValue ys % M⌝))) $$ [y z n Hy]
  · wp_if_destruct
    · wp_apply wp_alias x y
      rw [decide_eq_false hxy]
      wp_auto
      have call := wp_trunc slice.nil y [] ys (some (DFrac.own 1)) n
        (by simp [sameInput]) (fun _ => ny) hn
      simp only [operand] at call
      wp_apply call $$ [Hy] as %r ⟨%rs, Hr, -, -, Hy, %hr⟩
      · iframe Hy
        isplitr
        · iapply ownSlice_nil
        iapply ownSliceCap_nil
      iframe z n
      isplitr
      · ipureintro; rfl
      iexists r, rs
      iframe y Hr
      isplitl
      · iintro _; iframe
      ipureintro; exact hr
    iframe z n
    iexists y, ys
    iframe y Hy
    isplitr
    · iintro H; iframe
    ipureintro; exact ⟨ny, (Int.emod_eq_of_lt (natValue_nonneg _) (fit.mp (by omega))).symm⟩
  iintro %ret ⟨%hr, z, n, %r, %rs, y, Hr, Hback, %nr, %vr⟩
  subst ret
  wp_auto
  wp_method_call
  wp_auto
  wp_apply wp_cmp x r xs rs _ _ (fun _ => nx) (fun _ => nr) $$ [$Hx $Hr] as ⟨Hx, Hr⟩
  have hr : natValue rs < M := by rw [vr]; exact Int.emod_lt_of_pos _ hm
  have hv : (natValue xs - natValue ys) % M = (natValue xs - natValue rs) % M := by
    rw [Int.sub_emod, vr, Int.emod_eq_of_lt (natValue_nonneg _) hx]
  rw [hv]
  wp_if_destruct
  · have ge : natValue rs ≤ natValue xs := by
      apply Classical.byContradiction; intro h
      rw [Int.sign_eq_neg_one_of_neg (by omega)] at Hif
      word
    wp_method_call
    wp_auto
    have call := wp_sub x x r xs xs rs none (some (DFrac.own 1))
      (by simp [sameInput]) (by simp [sameInput]) nx nr ge
    simp only [operand] at call
    wp_apply call $$ [$Hx $Hxc $Hr] as %p ⟨%vs, Hp, Hpc, -, -, Hr, %hv⟩
    ihave Hy := Hback $$ Hr
    iapply HΦ
    iexists vs
    iframe
    ipureintro
    have := natValue_nonneg rs
    exact ⟨hv.1, hv.2.trans (Int.emod_eq_of_lt (by omega) (by unfold M; omega)).symm⟩
  have lt : natValue xs < natValue rs := by
    apply Classical.byContradiction; intro h
    by_cases e : natValue xs = natValue rs
    · rw [e, Int.sub_self, Int.sign_zero] at Hif; exact Hif (by decide)
    rw [Int.sign_eq_one_of_pos (by omega)] at Hif
    exact Hif (by decide)
  wp_method_call
  wp_auto
  have call := wp_sub x r x xs rs xs (some (DFrac.own 1)) none
    (by simp [sameInput]) (by simp [sameInput]) nr nx (by omega)
  simp only [operand] at call
  wp_apply call $$ [$Hx $Hxc $Hr] as %p ⟨%vs, Hp, Hpc, -, Hr, -, %hvs⟩
  ihave Hy := Hback $$ Hr
  ihave HI : (∃ (p : GoSlice) (vs : List w64), "z" ∷ z_ptr ↦ p ∗ "n" ∷ n_ptr ↦ n ∗
      "Hp" ∷ p ↦* vs ∗ "Hpc" ∷ ownSliceCap w64 p (DFrac.own 1) ∗
      "%he" ∷ ⌜natValue vs = natValue rs - natValue xs⌝ : IProp GF) $$ [z n Hp Hpc]
  · iexists p, vs
    iframe
    ipureintro; exact hvs.2
  wp_for HI

  ihave %lp := ownSlice_len $$ Hp
  ihave %bp := words_bound _ _ _ $$ Hp
  unfold maxAddr at bp
  by_cases more : uint.Z (p.len * W64 64) < uint.Z n
  · rw [decide_eq_true more, ite_eq_left rfl]
    wp_auto
    wp_apply wp_slice_literal (V := w64) (t := Word.ty) [W64 0]
    isplitr
    · ipureintro; rfl
    iintro %sl ⟨Hsl, -⟩
    wp_apply wp_slice_append (V := w64) p vs _ [W64 0] (DFrac.own 1)
      $$ [Hp Hpc Hsl] as %p' ⟨Hp, Hpc, -⟩
    · iframe
    wp_for_post
    iframe
    iexists p', vs ++ [W64 0]
    iframe
    ipureintro
    rw [natValue_snoc, show uint.Z (W64 0) = 0 from rfl, Int.mul_zero, Int.add_zero]
    exact he
  rw [decide_eq_false more, ite_eq_right (by decide), ite_eq_right (by decide)]
  have hlen : n.toNat ≤ 64*vs.length := by word
  wp_auto


  rename_i key
  irename : (key ↦ zero_val w64 : IProp GF) => key
  ihave HI : (∃ (j w : w64) (us : List w64), "i" ∷ i_ptr ↦ j ∗ "key" ∷ key ↦ w ∗
      "z" ∷ z_ptr ↦ p ∗ "Hp" ∷ p ↦* us ∗
      "%hi" ∷ ⌜0 ≤ sint.Z j ∧ sint.Z j ≤ sint.Z p.len ∧ us.length = vs.length ∧
        (∀ l, sint.nat j ≤ l → us[l]? = vs[l]?) ∧
        natValue (us.take (sint.nat j)) + natValue (vs.take (sint.nat j)) + 1 = radix (sint.nat j)⌝ :
        IProp GF) $$ [i key z Hp]
  · iexists (W64 0), (zero_val w64), vs
    iframe
    ipureintro
    exact ⟨by decide, by word, rfl, fun _ _ => rfl, by rfl⟩
  wp_for HI
  obtain ⟨hj, hj', hu, ht, hev⟩ := hi
  by_cases step : sint.Z j < sint.Z p.len
  · rw [decide_eq_true step, ite_eq_left rfl]
    have hi : sint.nat j < vs.length := by word
    have hv := ht (sint.nat j) (by omega)
    rw [List.getElem?_eq_getElem hi] at hv
    wp_auto
    rw [ite_eq_left (And.intro hj step)]
    wp_apply wp_load_slice_index p (sint.Z j) us _ vs[sint.nat j] hj $$ [Hp] as Hp
    · iframe; ipureintro; exact hv
    try wp_auto
    rw [ite_eq_left (And.intro hj step)]
    wp_apply wp_load_slice_index p (sint.Z j) us _ vs[sint.nat j] hj $$ [Hp] as Hp
    · iframe; ipureintro; exact hv
    try wp_auto
    rw [ite_eq_left (And.intro hj step)]
    wp_apply wp_store_slice_index p (sint.Z j) us _ $$ [Hp] as Hp
    · iframe; ipureintro; word
    wp_for_post
    iframe
    iexists (j + W64 1), j, us.set (sint.nat j) (~~~vs[sint.nat j])
    iframe
    ipureintro
    rw [show sint.nat (j + W64 1) = sint.nat j + 1 by word]
    exact ⟨by word, by word, by rw [List.length_set, hu], complement_step vs us _ hi hu ht hev⟩
  rw [decide_eq_false step, ite_eq_right (by decide), ite_eq_right (by decide)]
  rw [show sint.nat j = vs.length by word, ← hu, List.take_length, hu, List.take_length] at hev
  wp_auto
  wp_method_call
  wp_auto
  have trunc := wp_trunc p p us us none n (by simp [sameInput]) (by omega) hn
  simp only [operand] at trunc
  wp_apply trunc $$ [$Hp $Hpc] as %q ⟨%qs, Hq, Hqc, -, -, %hq⟩
  icases natOne_of_init $$ Hpkg with ⟨%one, #Hone, #Hwords⟩
  wp_auto
  wp_method_call
  wp_auto
  have add := wp_add q q one qs qs [W64 1] none (some DFrac.discard) (by simp [sameInput])
    (by simp [sameInput]) hq.1 (by simp [natNormalized]) q rfl rfl
  simp only [operand] at add
  wp_apply add $$ [$Hq $Hqc $Hwords] as %z ⟨%zs, Hz, Hzc, -, -, -, %hz⟩
  iapply HΦ
  iexists zs
  iframe
  ipureintro
  refine ⟨hz.1, ?_⟩
  rw [hz.2, hq.2, show natValue [W64 1] = 1 from rfl]
  exact complement_result (natValue_nonneg _) hr lt hlen (by rw [← he]; exact hev)


end proof

end Perennial
