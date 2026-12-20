/- The magnitude division dispatcher. Each path borrows its inputs before
overwriting the corresponding destination. -/
module

public import Perennial.Proof.math.big.OwnedDivision
public import Perennial.Spec.math.big.nat__divW
public import Perennial.Spec.math.big.nat__setWord
public import Perennial.Spec.math.big.nat__set
public import Perennial.Spec.math.big.nat__cmp
public import Perennial.Spec.math.big.getStack
public import Perennial.Spec.math.big.stack__free

@[expose] public section

noncomputable section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

structure DivisionFrame (F R : IProp GF) (z t x y : GoSlice)
    (xs ys : List w64) : Prop where
  read : F ⊢ ∃ a b : DFrac, x ↦*{a} xs ∗ y ↦*{b} ys ∗ (x ↦*{a} xs -∗ y ↦*{b} ys -∗ F)
  short : F ⊢ ∃ (zs ts : List w64) (d : Option DFrac), ⌜sameInput d z x zs xs⌝ ∗
    z ↦* zs ∗ ownSliceCap w64 z (DFrac.own 1) ∗ operand d x xs ∗
    (operand d x xs -∗ R ∗ t ↦* ts ∗ ownSliceCap w64 t (DFrac.own 1))
  long : F ⊢ ∃ (ts : List w64) (dx dy : Option DFrac),
    ⌜sameInput dx t x ts xs ∧ sameInput dy t y ts ys⌝ ∗
    t ↦* ts ∗ ownSliceCap w64 t (DFrac.own 1) ∗ operand dx x xs ∗ operand dy y ys ∗
    (operand dx x xs -∗ operand dy y ys -∗ R ∗ ∃ zs : List w64,
      z ↦* zs ∗ ownSliceCap w64 z (DFrac.own 1))

abbrev magnitudeDivFor (P : Int → Prop) : Prop :=
  ∀ (p : Loc) (n : w64) (F R : IProp GF) (z t x y : GoSlice) (xs ys : List w64),
    natNormalized xs → natNormalized ys → ys ≠ [] → P (natValue ys) → DivisionFrame F R z t x y xs ys →
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ optionalStack p n ∗ F }}
      (App (App (App (App (Val (z @!! nat.ty @!! go!"div")) (Val #p)) (Val #t)) (Val #x)) (Val #y))
    {{ (q r : GoSlice), RET (PairV #q #r); ∃ (qs rs : List w64),
        optionalStack p n ∗ R ∗ q ↦* qs ∗ ownSliceCap w64 q (DFrac.own 1) ∗ backing z q ∗
        r ↦* rs ∗ ownSliceCap w64 r (DFrac.own 1) ∗
        ⌜natNormalized qs ∧ natNormalized rs ∧ natValue xs = natValue qs * natValue ys + natValue rs ∧
          natValue rs < natValue ys⌝ }}

abbrev magnitudeDiv : Prop :=
  ∀ (p : Loc) (n : w64) (F R : IProp GF) (z t x y : GoSlice) (xs ys : List w64),
    natNormalized xs → natNormalized ys → ys ≠ [] → DivisionFrame F R z t x y xs ys →
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ optionalStack p n ∗ F }}
      (App (App (App (App (Val (z @!! nat.ty @!! go!"div")) (Val #p)) (Val #t)) (Val #x)) (Val #y))
    {{ (q r : GoSlice), RET (PairV #q #r); ∃ (qs rs : List w64),
        optionalStack p n ∗ R ∗ q ↦* qs ∗ ownSliceCap w64 q (DFrac.own 1) ∗ backing z q ∗
        r ↦* rs ∗ ownSliceCap w64 r (DFrac.own 1) ∗
        ⌜natNormalized qs ∧ natNormalized rs ∧ natValue xs = natValue qs * natValue ys + natValue rs ∧
          natValue rs < natValue ys⌝ }}

abbrev divideAt (p : Loc) (S F R : IProp GF) (z t x y : GoSlice) (xs ys : List w64) : Prop :=
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ S ∗ F }}
      (App (App (App (App (Val (z @!! nat.ty @!! go!"div")) (Val #p)) (Val #t)) (Val #x)) (Val #y))
    {{ (q r : GoSlice), RET (PairV #q #r); ∃ (qs rs : List w64),
        S ∗ R ∗ q ↦* qs ∗ ownSliceCap w64 q (DFrac.own 1) ∗ backing z q ∗
        r ↦* rs ∗ ownSliceCap w64 r (DFrac.own 1) ∗
        ⌜natNormalized qs ∧ natNormalized rs ∧ natValue xs = natValue qs * natValue ys + natValue rs ∧
          natValue rs < natValue ys⌝ }}

abbrev largeAt (p : Loc) (S F R : IProp GF) (z t x y : GoSlice) (xs ys : List w64) : Prop :=
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ S ∗ F }}
      (App (App (App (App (Val (z @!! nat.ty @!! go!"divLarge")) (Val #p)) (Val #t)) (Val #x)) (Val #y))
    {{ (q r : GoSlice), RET (PairV #q #r); ∃ (qs rs : List w64),
        S ∗ R ∗ q ↦* qs ∗ ownSliceCap w64 q (DFrac.own 1) ∗ backing z q ∗
        r ↦* rs ∗ ownSliceCap w64 r (DFrac.own 1) ∗
        ⌜natNormalized qs ∧ natNormalized rs ∧ natValue xs = natValue qs * natValue ys + natValue rs ∧
          natValue rs < natValue ys⌝ }}

variable [package_sem : math.big.Assumptions]

set_option maxHeartbeats 2000000 in
theorem wp_divideAt {P : Int → Prop}
    (large : largeDivisionFor (GF := GF) (hG := hG) P)
    (wp_divW : nat.divW.spec (GF := GF) (hG := hG))
    (wp_setWord : nat.setWord.spec (GF := GF) (hG := hG))
    (wp_set : nat.set.spec (GF := GF) (hG := hG))
    (wp_cmp : nat.cmp.spec (GF := GF) (hG := hG))
    (wp_get : getStack.spec (GF := GF) (hG := hG))
    (wp_free : stack.free.spec (GF := GF) (hG := hG))
    (p : Loc) (S F R : IProp GF) (z t x y : GoSlice) (xs ys : List w64)
    (nx : natNormalized xs) (ny : natNormalized ys) (ne : ys ≠ [])
    (frame : DivisionFrame F R z t x y xs ys)
    (ok : P (natValue ys))
    (run : p ≠ null → 2 ≤ ys.length → ys.length ≤ xs.length → largeAt p S F R z t x y xs ys) :
    divideAt p S F R z t x y xs ys := by
  unfold divideAt
  wp_start as ⟨Hp, HF⟩
  icases frame.read $$ HF with ⟨%a, %b, Hx, Hy, Hback⟩
  ihave %ly := ownSlice_len $$ Hy
  have hy : 0 < ys.length := List.length_pos_iff.mpr ne
  wp_auto
  wp_apply wp_with_defer as %defer Hdefer
  rw [decide_eq_false (show y.len ≠ W64 0 by word)]
  wp_auto
  wp_if_destruct

  · obtain ⟨w, rfl⟩ := List.length_eq_one_iff.mp (show ys.length = 1 by word)
    have pos := natValue_pos [w] ne ny
    simp only [natValue, Int.mul_zero, Int.add_zero] at pos
    rw [ite_eq_left (by word)]
    wp_apply wp_load_slice_index y (sint.Z (W64 0)) [w] b w (by word) $$ [Hy] as Hy
    · iframe; ipureintro; rfl
    ihave HF := Hback $$ Hx Hy
    icases frame.short $$ HF with ⟨%zs, %ts, %d, %ax, Hz, Hzc, Hx, Hret⟩
    wp_method_call
    wp_auto
    wp_apply wp_divW z x zs xs d w ax nx pos $$ [$Hz $Hzc $Hx] as %q %u ⟨%qs, Hq, Hqc, Hback, Hx, %hv⟩
    icases Hret $$ Hx with ⟨HR, Ht, Htc⟩
    wp_method_call
    wp_auto
    wp_apply wp_setWord t ts u $$ [$Ht $Htc] as %r ⟨Hr, Hrc, -⟩
    iapply HΦ
    iexists qs, (if u = W64 0 then [] else [u])
    iframe
    ipureintro
    refine ⟨hv.1, ?_, ?_⟩
    · split
      · exact fun h => by cases h
      rename_i hu
      simpa [natNormalized] using hu
    split
    · subst u; simpa only [natValue, Int.mul_zero, Int.add_zero, show uint.Z (W64 0) = 0 from rfl] using hv.2
    simpa [natValue] using hv.2
  wp_method_call
  wp_auto
  wp_apply wp_cmp x y xs ys a b (fun _ => nx) (fun _ => ny) $$ [$Hx $Hy] as ⟨Hx, Hy⟩
  ihave HF := Hback $$ Hx Hy
  wp_if_destruct
  · icases frame.long $$ HF with ⟨%ts, %dx, %dy, %ha, Ht, Htc, Hx, Hy, Hret⟩
    have lt : natValue xs < natValue ys := by
      rcases Int.lt_trichotomy (natValue xs) (natValue ys) with h|h|h
      · exact h
      · rw [h, Int.sub_self] at Hif; contradiction
      rw [Int.sign_eq_one_of_pos (by omega)] at Hif; contradiction
    ihave %hw : ⌜0 ≤ sint.Z z.len ∧ sint.Z z.len ≤ sint.Z z.cap⌝ $$ [Hx Hy Hret]
    · icases Hret $$ Hx Hy with ⟨-, %zs, Hz, -⟩
      ihave %wf := ownSlice_wf $$ Hz
      ipureintro; omega
    rw [ite_eq_left (by word)]
    wp_auto
    wp_method_call
    wp_auto
    wp_apply wp_set t ts x xs dx ha.1 t rfl rfl $$ [$Ht $Htc $Hx] as %r ⟨Hr, Hrc, -, Hx⟩
    icases Hret $$ Hx Hy with ⟨HR, %zs, Hz, Hzc⟩
    icases ownSlice_slice_with_cap (W64 0) (W64 0) z zs ⟨by decide, by decide, hw.1⟩
      $$ [$Hz $Hzc] with ⟨-, Hq, Hqc⟩
    simp only [subslice, show sint.nat (W64 0) = 0 from rfl, List.take_zero, List.drop_zero]
    iapply HΦ
    iexists [], xs
    ihave Hb : (backing z (slice.slice z w64 (W64 0) (W64 0)) : IProp GF) $$ []
    · unfold backing; ileft; ipureintro; rw [(slice_prefix_len _ _).1]
    iframe
    ipureintro
    exact ⟨by simp [natNormalized], nx, by simp [natValue], lt⟩
  have hl : ys.length ≤ xs.length := by
    apply Nat.le_of_not_gt
    intro h
    have lt := natValue_lt_of_length_lt xs ys ny h
    rw [Int.sign_eq_neg_one_of_neg (by omega)] at Hif
    contradiction
  have hn : 2 ≤ ys.length := by word
  wp_if_destruct
  · wp_apply wp_get as %ptr Hstack
    icases frame.long $$ HF with ⟨%ts, %dx, %dy, %ha, Ht, Htc, Hx, Hy, Hret⟩
    rw (occs := .pos [2]) [method_unfold]
    wp_auto
    wp_apply wp_divLarge_owned large ptr (W64 0) R z t x y ts xs ys dx dy ha.1 ha.2 ny hn hl ok
      $$ [$Hstack $Ht $Htc $Hx $Hy $Hret] as %q %r ⟨%qs, %rs, Hstack, HR, Hq, Hqc, Hback, Hr, Hrc, %hv⟩
    wp_apply wp_free ptr (W64 0) $$ [$Hstack]
    iapply HΦ; iexists qs, rs; iframe; ipureintro; exact hv
  wp_method_call
  wp_auto
  have call := run Hif hn hl
  unfold largeAt at call
  wp_apply call $$ [$Hp $HF] as %q %r ⟨%qs, %rs, Hp, HR, Hq, Hqc, Hback, Hr, Hrc, %hv⟩
  iapply HΦ; iexists qs, rs; iframe; ipureintro; exact hv

theorem wp_magnitudeDivFor {P : Int → Prop}
    (large : largeDivisionFor (GF := GF) (hG := hG) P)
    (wp_divW : nat.divW.spec (GF := GF) (hG := hG))
    (wp_setWord : nat.setWord.spec (GF := GF) (hG := hG))
    (wp_set : nat.set.spec (GF := GF) (hG := hG))
    (wp_cmp : nat.cmp.spec (GF := GF) (hG := hG))
    (wp_get : getStack.spec (GF := GF) (hG := hG))
    (wp_free : stack.free.spec (GF := GF) (hG := hG)) :
    magnitudeDivFor (GF := GF) (hG := hG) P := fun p n F R z t x y xs ys nx ny ne ok frame => by
  apply wp_divideAt large wp_divW wp_setWord wp_set wp_cmp wp_get wp_free p (optionalStack p n)
    F R z t x y xs ys nx ny ne frame ok
  intro hp hn hl
  unfold largeAt optionalStack
  rw [ite_eq_right hp]
  iintro %Φ ⟨#Hpkg, Hp, HF⟩ HΦ
  icases frame.long $$ HF with ⟨%ts, %dx, %dy, %ha, Ht, Htc, Hx, Hy, Hret⟩
  wp_apply wp_divLarge_owned large p n R z t x y ts xs ys dx dy ha.1 ha.2 ny hn hl ok
    $$ [$Hp $Ht $Htc $Hx $Hy $Hret] as %q %r ⟨%qs, %rs, Hp, HR, Hq, Hqc, Hback, Hr, Hrc, %hv⟩
  iapply HΦ; iexists qs, rs; iframe; ipureintro; exact hv

theorem wp_magnitudeDiv
    (large : largeDivision (GF := GF) (hG := hG))
    (wp_divW : nat.divW.spec (GF := GF) (hG := hG))
    (wp_setWord : nat.setWord.spec (GF := GF) (hG := hG))
    (wp_set : nat.set.spec (GF := GF) (hG := hG))
    (wp_cmp : nat.cmp.spec (GF := GF) (hG := hG))
    (wp_get : getStack.spec (GF := GF) (hG := hG))
    (wp_free : stack.free.spec (GF := GF) (hG := hG)) :
    magnitudeDiv (GF := GF) (hG := hG) := fun p n F R z t x y xs ys nx ny ne frame =>
  wp_magnitudeDivFor large wp_divW wp_setWord wp_set wp_cmp wp_get wp_free
    p n F R z t x y xs ys nx ny ne trivial frame

end Perennial.math.big
