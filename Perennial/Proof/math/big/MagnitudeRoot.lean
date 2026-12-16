/- Integer square root by decreasing Newton iterates. -/
module

public import Perennial.Proof.math.big.Newton
public import Perennial.Proof.math.big.DivisionAlias
public import Perennial.Spec.math.big.nat__bitLen
public import Perennial.Spec.math.big.nat__setUint64
public import Perennial.Spec.math.big.nat__lsh
public import Perennial.Spec.math.big.nat__rsh
public import Perennial.Spec.math.big.nat__add

@[expose] public section

noncomputable section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

private theorem next_even (j : w64) :
    (j + W64 1) &&& W64 1 = W64 0 ↔ j &&& W64 1 ≠ W64 0 := by
  simp only [ne_eq, ← BitVec.toNat_inj]
  simp [W64]
  omega

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : math.big.Assumptions]

abbrev magnitudeRoot : Prop :=
  ∀ (p : Loc) (n : w64) (z x : GoSlice) (zs xs : List w64) (dx : Option DFrac),
    sameInput dx z x zs xs → natNormalized xs →
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ optionalStack p n ∗
        z ↦* zs ∗ ownSliceCap w64 z (DFrac.own 1) ∗ productOperand dx x xs }}
      (App (App (Val (z @!! nat.ty @!! go!"sqrt")) (Val #p)) (Val #x))
    {{ (r : GoSlice), RET #r; ∃ rs : List w64, optionalStack p n ∗
        r ↦* rs ∗ ownSliceCap w64 r (DFrac.own 1) ∗ productOperand dx x xs ∗
        ⌜natNormalized rs ∧ natValue rs = floorRoot (natValue xs)⌝ }}

abbrev magnitudeRootFor (Q : Int → Prop) : Prop :=
  ∀ (p : Loc) (n : w64) (z x : GoSlice) (zs xs : List w64) (dx : Option DFrac),
    sameInput dx z x zs xs → natNormalized xs → Q (natValue xs) →
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ optionalStack p n ∗
        z ↦* zs ∗ ownSliceCap w64 z (DFrac.own 1) ∗ productOperand dx x xs }}
      (App (App (Val (z @!! nat.ty @!! go!"sqrt")) (Val #p)) (Val #x))
    {{ (r : GoSlice), RET #r; ∃ rs : List w64, optionalStack p n ∗
        r ↦* rs ∗ ownSliceCap w64 r (DFrac.own 1) ∗ productOperand dx x xs ∗
        ⌜natNormalized rs ∧ natValue rs = floorRoot (natValue xs)⌝ }}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem wp_magnitudeRootFor {P Q : Int → Prop}
    (div : magnitudeDivFor (GF := GF) (hG := hG) P)
    (fits : ∀ x, Q x → ∀ d : Int, d ≤ 2^((x.toNat.log2+2)/2) → P d)
    (wp_cmp : nat.cmp.spec (GF := GF) (hG := hG))
    (wp_set : nat.set.spec (GF := GF) (hG := hG))
    (wp_alias : math.big.alias.spec (GF := GF) (hG := hG))
    (wp_get : getStack.spec (GF := GF) (hG := hG))
    (wp_free : stack.free.spec (GF := GF) (hG := hG))
    (wp_setUint64 : nat.setUint64.spec (GF := GF) (hG := hG))
    (wp_bitLen : nat.bitLen.spec (GF := GF) (hG := hG))
    (wp_lsh : nat.lsh.spec (GF := GF) (hG := hG))
    (wp_rsh : nat.rsh.spec (GF := GF) (hG := hG))
    (wp_add : nat.add.spec (GF := GF) (hG := hG)) :
    magnitudeRootFor (GF := GF) (hG := hG) Q := fun p sn z x zs xs dx ax nx size => by
  wp_start as ⟨Hp, Hz, Hzc, Hx⟩
  ihave %lx := productOperand.info z x zs xs dx ax $$ [$Hz $Hx]
  icases natOne_of_init $$ Hpkg with ⟨%one, #Hone, #Hwords⟩
  icases productOperand.words dx x xs $$ Hx with ⟨Hx, Hclose⟩
  icases (half_words z zs).1 $$ Hz with ⟨Hz, Hz'⟩
  icases read_operand z x zs xs dx ax $$ [$Hz $Hx] with ⟨Hx, Hback⟩
  wp_auto
  wp_apply wp_with_defer as %defer Hdefer
  wp_method_call
  wp_auto
  wp_apply wp_cmp x one xs [W64 1] _ DFrac.discard (fun _ => nx) (by simp [natNormalized])
    $$ [$Hx $Hwords] as ⟨Hx, -⟩
  icases Hback $$ Hx with ⟨Hz, Hx⟩
  ihave Hz := (half_words z zs).2 $$ [$Hz $Hz']
  rw [show natValue [W64 1] = 1 from rfl]
  wp_if_destruct
  · have le : natValue xs ≤ 1 := by
      apply Int.le_of_not_gt
      intro h
      rw [Int.sign_eq_one_of_pos (by omega)] at Hif; contradiction
    wp_method_call
    wp_auto
    wp_apply wp_set z zs x xs dx ax z rfl rfl $$ [$Hz $Hzc $Hx] as %r ⟨Hr, Hrc, -, Hx⟩
    ihave Hx := Hclose $$ Hx
    iapply HΦ
    iexists xs
    iframe
    ipureintro; exact ⟨nx, (floorRoot_small (natValue_nonneg xs) le).symm⟩
  have pos : 1 < natValue xs := by
    rcases Int.lt_trichotomy (natValue xs) 1 with h|h|h
    · rw [Int.sign_eq_neg_one_of_neg (by omega)] at Hif; contradiction
    · rw [h, Int.sub_self] at Hif; contradiction
    exact h
  have nonempty : 0 < xs.length := by
    apply List.length_pos_iff.mpr
    intro he; simp [he, natValue] at pos
  ihave Hx := Hclose $$ Hx
  wp_apply wp_alias z x
  open Classical in
    let recv := if apart (GF := GF) (hG := hG) z x then z else slice.nil
  icases square_destination z x zs xs dx ax (by omega) recv rfl $$ [$Hz $Hzc $Hx]
    with ⟨%ws, -, Hs, Hc, Hx, Hxc⟩
  wp_bind (If _ _ _)
  iapply (wp_wand (Φ := fun ret => iprop(⌜ret = executeVal⌝ ∗ z_ptr ↦ recv))) $$ [z]
  · wp_if_destruct
    · unfold recv
      rw [ite_eq_right (show ¬ apart (GF := GF) (hG := hG) z x from fun h => h Hif)]
      iframe
    unfold recv
    rw [ite_eq_left (show apart (GF := GF) (hG := hG) z x from Hif)]
    iframe
  iintro %ret ⟨%hex, z⟩
  subst ret
  ihave %wf := ownSlice_wf $$ Hs
  wp_auto
  iunfold optionalStack at Hp
  wp_if_destruct
  focus
    wp_apply wp_get as %ptr Hstack
    let loc := ptr
    let len := W64 0
  rotate_left
  focus
    rw [ite_eq_right Hif]
    irename Hp => Hstack
    let loc := p
    let len := sn
  rotate_left
  all_goals
    first | rw (occs := .pos [2]) [method_unfold] | wp_method_call
    wp_auto
    wp_apply wp_setUint64 recv ws (W64 1) $$ [$Hs $Hc] as %a ⟨Ha, Hac, Hsa⟩
    first | rw (occs := .pos [2]) [method_unfold] | wp_method_call
    wp_auto
    wp_apply wp_bitLen x xs _ nx $$ [$Hx] as %b ⟨Hx, %hb⟩
    rw [ite_eq_right (by omega)] at hb
    first | rw (occs := .pos [2]) [method_unfold] | wp_method_call
    wp_auto
    let k := (b + W64 1) / W64 2
    have lsh := wp_lsh a a [W64 1] [W64 1] none k (by simp [sameInput]) (by simp [natNormalized])
    simp only [operand] at lsh
    wp_apply lsh $$ [$Ha $Hac] as %v ⟨%vs, Hv, Hvc, Hav, -, %hv⟩
    ihave Hsv := backing.trans recv a v wf $$ [$Hsa $Hav]
    have bound : floorRoot (natValue xs) ≤ natValue vs := by
      rw [hv.2, show natValue [W64 1] = 1 from rfl, Int.one_mul]
      exact root_seed b hb

    let seed : Int := 2^(((natValue xs).toNat.log2+2)/2)
    have init : natValue vs = seed := by
      rw [hv.2, show natValue [W64 1] = 1 from rfl, Int.one_mul]
      unfold seed k
      congr 1; word
    ihave %nn : ⌜loc ≠ null⌝ $$ [Hstack]
    · iunfold ownStack at Hstack
      icases Hstack with ⟨%b0, %buf, Hptr, -⟩
      iapply typedPointsto_not_null $$ Hptr
    let dq := dx.getD (DFrac.own 1)
    ihave HI : (∃ (j : w64) (u w : GoSlice) (us vs' : List w64),
        "n" ∷ n_ptr ↦ j ∗ "z1" ∷ z1_ptr ↦ u ∗ "z2" ∷ z2_ptr ↦ w ∗
        "stk" ∷ stk_ptr ↦ loc ∗ "x" ∷ x_ptr ↦ x ∗ "Hstack" ∷ ownStack loc len ∗
        "Hx" ∷ x ↦*{dq} xs ∗ "Hu" ∷ u ↦* us ∗ "Huc" ∷ ownSliceCap w64 u (DFrac.own 1) ∗
        "Hw" ∷ w ↦* vs' ∗ "Hwc" ∷ ownSliceCap w64 w (DFrac.own 1) ∗
        "Hbuf" ∷ backing recv (if j &&& W64 1 = W64 0 then u else w) ∗
        "%hu" ∷ ⌜natNormalized us ∧ floorRoot (natValue xs) ≤ natValue us ∧ natValue us ≤ seed⌝ : IProp GF)
        $$ [n z1 z2 stk x Hstack Hx Hv Hvc Hsv]
    · iexists W64 0, v, slice.nil, vs, ([] : List w64)
      rw [ite_eq_left (by decide)]
      iframe
      isplitr
      · iapply ownSlice_nil
      isplitr
      · iapply ownSliceCap_nil
      ipureintro; exact ⟨hv.1, bound, Int.le_of_eq init⟩
    wp_for HI
    first | (wp_method_call; wp_auto) | (rw (occs := .pos [2]) [method_unfold]; wp_auto)
    have px : 0 < natValue xs := by omega
    have pu : 0 < natValue us := Int.lt_of_lt_of_le (floorRoot_pos px) hu.2.1
    have ne : us ≠ [] := by intro h; simp [h, natValue] at pu
    ihave %ww := ownSlice_wf $$ Hw
    have frame := division_frame (GF := GF) w slice.nil x u vs' [] xs us
      (some dq) (some (DFrac.own 1)) (by simp [divisionAlias]) (by simp [divisionAlias])
    have call := div loc len _ _ _ _ _ _ _ _ nx hu.1 ne (fits _ size _ hu.2.2) frame
    simp only [operand, optionalStack, ite_eq_right nn] at call
    wp_apply call $$ [Hstack Hw Hwc Hx Hu] as %q %r
      ⟨%qs, %rs, Hstack, ⟨Hx, Hu⟩, Hq, Hqc, Hwq, -, -, %hdiv⟩
    · iframe Hstack Hw Hwc Hx Hu
      isplitr
      · iapply ownSlice_nil
      iapply ownSliceCap_nil
    have hq : natValue xs / natValue us = natValue qs := by
      rw [hdiv.2.2.1, Int.add_comm, Int.add_mul_ediv_right _ _ (by omega),
        Int.ediv_eq_zero_of_lt (natValue_nonneg rs) hdiv.2.2.2, Int.zero_add]
    first | (wp_method_call; wp_auto) | (rw (occs := .pos [2]) [method_unfold]; wp_auto)
    have add := wp_add q q u qs qs us none (some (DFrac.own 1))
      (by simp [sameInput]) (by simp [sameInput]) hdiv.1 hu.1 q rfl rfl
    simp only [operand] at add
    wp_apply add $$ [$Hq $Hqc $Hu] as %d ⟨%ds, Hd, Hdc, Hqd, -, Hu, %hd⟩
    ihave Hwd := backing.trans w q d ww $$ [$Hwq $Hqd]
    first | (wp_method_call; wp_auto) | (rw (occs := .pos [2]) [method_unfold]; wp_auto)
    have rsh := wp_rsh d d ds ds none (W64 1) (by simp [sameInput]) hd.1
    simp only [operand] at rsh
    wp_apply rsh $$ [$Hd $Hdc] as %e ⟨%es, He, Hec, Hde, -, %he⟩
    ihave Hwe := backing.trans w d e ww $$ [$Hwd $Hde]
    have step : natValue es = (natValue xs / natValue us + natValue us) / 2 := by
      rw [he.2, hd.2, hq]; rfl
    first | (wp_method_call; wp_auto) | (rw (occs := .pos [2]) [method_unfold]; wp_auto)
    wp_apply wp_cmp e u es us _ _ (fun _ => he.1) (fun _ => hu.1) $$ [$He $Hu] as ⟨He, Hu⟩
    wp_if_destruct


    rotate_left
    · wp_for_post
      iframe
      iexists j + W64 1, e, u, es, us
      iframe
      isplitl
      · by_cases even : j &&& W64 1 = W64 0
        · rw [ite_eq_left even, ite_eq_right (fun h => (next_even j).mp h even)]
          iexact Hbuf
        rw [ite_eq_right even, ite_eq_left ((next_even j).mpr even)]
        iapply backing.trans recv w e wf $$ [$Hbuf $Hwe]
      ipureintro
      refine ⟨he.1, step.symm ▸ root_step px hu.2.1,?_⟩
      have lt : natValue es < natValue us := by
        apply Int.lt_of_not_ge
        intro ge
        rcases show natValue us = natValue es ∨ natValue us < natValue es by omega with e | e
        · rw [e,Int.sub_self] at Hif; contradiction
        rw [Int.sign_eq_one_of_pos (by omega)] at Hif; contradiction
      exact Int.le_trans (Int.le_of_lt lt) hu.2.2
    have le : natValue us ≤ natValue es := by
      apply Int.le_of_not_gt
      intro h
      rw [Int.sign_eq_neg_one_of_neg (by omega)] at Hif
      contradiction
    have ans := root_stop px hu.2.1 (by rw [← step]; exact le)
    wp_if_destruct
    rotate_left
    focus
      rw [ite_eq_right Hif]
      ihave Hbuf := backing.trans recv w e wf $$ [$Hbuf $Hwe]
      icases backing.recover recv e es wf $$ [$Hbuf $He $Hec] with ⟨%old, Hz, Hzc⟩
      first | (wp_method_call; wp_auto) | (rw (occs := .pos [2]) [method_unfold]; wp_auto)
      have copy := wp_set recv old u us (some (DFrac.own 1)) (by simp [sameInput]) recv rfl rfl
      simp only [operand] at copy
      wp_apply copy $$ [$Hz $Hzc $Hu] as %out ⟨Hu, Huc, -, -⟩
    all_goals
      wp_for_post
      try wp_apply wp_free loc len $$ [$Hstack]
      iapply HΦ
      iexists us
      unfold optionalStack
      first | rw [ite_eq_right (show p ≠ null by assumption)] | simp only [↓reduceIte]
      iframe
      isplitl
      · unfold dq
        cases dx with
        | none => simp only [productOperand]; ipureintro; trivial
        | some d => simp only [productOperand, Option.getD]; iframe
      ipureintro; exact ⟨hu.1, ans⟩




theorem wp_magnitudeRoot
    (div : magnitudeDiv (GF := GF) (hG := hG))
    (wp_cmp : nat.cmp.spec (GF := GF) (hG := hG))
    (wp_set : nat.set.spec (GF := GF) (hG := hG))
    (wp_alias : math.big.alias.spec (GF := GF) (hG := hG))
    (wp_get : getStack.spec (GF := GF) (hG := hG))
    (wp_free : stack.free.spec (GF := GF) (hG := hG))
    (wp_setUint64 : nat.setUint64.spec (GF := GF) (hG := hG))
    (wp_bitLen : nat.bitLen.spec (GF := GF) (hG := hG))
    (wp_lsh : nat.lsh.spec (GF := GF) (hG := hG))
    (wp_rsh : nat.rsh.spec (GF := GF) (hG := hG))
    (wp_add : nat.add.spec (GF := GF) (hG := hG)) :
    magnitudeRoot (GF := GF) (hG := hG) := fun p n z x zs xs d ax nx =>
  wp_magnitudeRootFor (P := fun _ => True) (Q := fun _ => True)
    (fun p n F R z t x y xs ys nx ny ne _ => div p n F R z t x y xs ys nx ny ne)
    (fun _ _ _ _ => trivial) wp_cmp wp_set wp_alias wp_get wp_free wp_setUint64 wp_bitLen wp_lsh wp_rsh wp_add
    p n z x zs xs d ax nx trivial

end Perennial.math.big
