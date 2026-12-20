/- General multiplication with an optional scratch stack and receiver aliasing. -/
module

public import Perennial.Proof.math.big.LendStack
public import Perennial.Proof.math.big.LargeProduct
public import Perennial.Proof.math.big.Make
public import Perennial.Proof.math.big.Normalize
public import Perennial.Spec.math.big.getStack
public import Perennial.Spec.math.big.stack__free
public import Perennial.Spec.math.big.nat__mulAddWW

@[expose] public section

noncomputable section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : math.big.Assumptions]

abbrev magnitudeMulBackingAt (p : Loc) (n : w64) (z x y : GoSlice) (zs xs ys : List w64) (dx dy : Option DFrac) : Prop :=
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ optionalStack p n ∗
        z ↦* zs ∗ ownSliceCap w64 z (DFrac.own 1) ∗ productOperand dx x xs ∗ productOperand dy y ys }}
      (App (App (App (Val (z @!! nat.ty @!! go!"mul")) (Val #p)) (Val #x)) (Val #y))
    {{ (r : GoSlice), RET #r; ∃ rs : List w64, optionalStack p n ∗
        backing z r ∗ r ↦* rs ∗ ownSliceCap w64 r (DFrac.own 1) ∗ productOperand dx x xs ∗ productOperand dy y ys ∗
        ⌜natNormalized rs ∧ natValue rs = natValue xs * natValue ys⌝ }}

abbrev magnitudeMulBacking : Prop :=
  ∀ (p : Loc) (n : w64) (z x y : GoSlice) (zs xs ys : List w64) (dx dy : Option DFrac),
    sameInput dx z x zs xs → sameInput dy z y zs ys →
    magnitudeMulBackingAt (GF := GF) (hG := hG) p n z x y zs xs ys dx dy

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem wp_mul_ordered
    (wp_alias : math.big.alias.spec (GF := GF) (hG := hG))
    (wp_make : nat.make.spec (GF := GF) (hG := hG))
    (wp_norm : nat.norm.spec (GF := GF) (hG := hG))
    (wp_mulAddWW : nat.mulAddWW.spec (GF := GF) (hG := hG))
    (wp_basicMul : basicMul.spec (GF := GF) (hG := hG))
    (wp_get : getStack.spec (GF := GF) (hG := hG))
    (wp_free : stack.free.spec (GF := GF) (hG := hG))
    (wp_save : stack.save.spec (GF := GF) (hG := hG))
    (wp_restore : stack.restore.spec (GF := GF) (hG := hG))
    (wp_nat : stack.nat.spec (GF := GF) (hG := hG))
    (wp_addTo : addTo.spec (GF := GF) (hG := hG))
    (p : Loc) (R : IProp GF) (s x y : GoSlice) (ws xs ys : List w64) (a c : Option DFrac)
    (ax : sameInput a s x ws xs) (ay : sameInput c s y ws ys)
    (loan : p ≠ null → productLoan p R s x y xs ys a c)
    (hord : ys.length ≤ xs.length)
    (large : 40 ≤ ys.length →
      (∀ N, fixedMul (GF := GF) (hG := hG) N) ∧ (∀ N, equalProduct (GF := GF) (hG := hG) N)) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ R ∗
        s ↦* ws ∗ ownSliceCap w64 s (DFrac.own 1) ∗ productOperand a x xs ∗ productOperand c y ys }}
      (App (App (App (Val (s @!! nat.ty @!! go!"mul")) (Val #p)) (Val #x)) (Val #y))
    {{ (r : GoSlice), RET #r; ∃ rs : List w64, R ∗ backing s r ∗
        r ↦* rs ∗ ownSliceCap w64 r (DFrac.own 1) ∗ productOperand a x xs ∗ productOperand c y ys ∗
        ⌜natNormalized rs ∧ natValue rs = natValue xs * natValue ys⌝ }} := by
  have make := wp_make_owned wp_make
  have norm := wp_norm_owned wp_norm
  wp_start as ⟨Hp, Hs, Hsc, Hx, Hy⟩
  ihave %ix := productOperand.info s x ws xs a ax $$ [$Hs $Hx]
  ihave %iy := productOperand.info s y ws ys c ay $$ [$Hs $Hy]
  ihave %ws' := ownSlice_wf $$ Hs
  unfold maxAddr at ix iy
  wp_auto
  wp_apply wp_with_defer as %defer Hdefer
  rw [decide_eq_false (show ¬ sint.Z x.len < sint.Z y.len by word)]
  wp_auto
  by_cases hzero : ys = []
  · have ey : y.len = W64 0 := by rw [hzero] at iy; simp only [List.length_nil] at iy; word
    by_cases ex : x.len = W64 0
    all_goals first | rw [decide_eq_true ex] | rw [decide_eq_false ex]
    all_goals
      wp_auto
      try rw [decide_eq_true ey]; wp_auto
      rw [ite_eq_left (by word)]
      wp_auto
      icases ownSlice_slice_with_cap (W64 0) (W64 0) s ws ⟨by decide, by decide, ws'.1⟩
        $$ [$Hs $Hsc] with ⟨-, Hr, Hrc⟩
      simp only [subslice, show sint.nat (W64 0) = 0 from rfl, List.take_zero, List.drop_zero]
      iapply HΦ
      iexists []
      iframe
      isplitr
      · unfold backing; ileft; ipureintro; rw [(slice_prefix_len _ _).1]
      ipureintro
      simp [hzero, natNormalized, natValue]
  have hpos : 0 < ys.length := List.length_pos_iff.mpr hzero
  rw [decide_eq_false (show x.len ≠ W64 0 by word)]
  wp_auto
  rw [decide_eq_false (show y.len ≠ W64 0 by word)]
  wp_auto
  by_cases ey : y.len = W64 1
  · rw [decide_eq_true ey]
    wp_auto
    obtain ⟨w, rfl⟩ := List.length_eq_one_iff.mp (show ys.length = 1 by word)
    icases productOperand.words c y [w] $$ Hy with ⟨Hy, Hcy⟩
    icases (half_words s ws).1 $$ Hs with ⟨Hlo, Hhi⟩
    icases read_operand s y ws [w] c ay $$ [$Hlo $Hy] with ⟨Hy, Hret⟩
    rw [ite_eq_left (by word)]
    wp_apply wp_load_slice_index y (sint.Z (W64 0)) [w] _ w (by decide) $$ [Hy] as Hy
    · iframe; ipureintro; rfl
    icases Hret $$ Hy with ⟨Hlo, Hy⟩
    ihave Hy := Hcy $$ Hy
    ihave Hs := (half_words s ws).2 $$ [$Hlo $Hhi]
    icases productOperand.words a x xs $$ Hx with ⟨Hx, Hcx⟩
    wp_method_call
    wp_auto
    wp_apply wp_mulAddWW s x ws xs a w (W64 0) ax $$ [$Hs $Hsc $Hx]
      as %r ⟨%rs, Hr, Hrc, Hb, Hx, %hr⟩
    ihave Hx := Hcx $$ Hx
    iapply HΦ
    iexists rs
    iframe
    ipureintro
    rw [show uint.Z (W64 0) = 0 from rfl] at hr
    simpa [natValue] using hr
  rw [decide_eq_false ey]
  wp_auto
  open Classical in
    let recv := if apart (GF := GF) (hG := hG) s x ∧ apart (GF := GF) (hG := hG) s y
      then s else slice.nil
  icases product_destination s x y ws xs ys a c ax ay (by word) (by word) recv rfl
    $$ [$Hs $Hsc $Hx $Hy] with ⟨%vs, %dx, %dy, %he, Hs, Hsc, Hx, Hxc, Hy, Hyc, Hret⟩
  wp_bind (If _ _ _)
  iapply (wp_wand (Φ := fun ret => iprop(⌜ret = executeVal⌝ ∗ z_ptr ↦ recv ∗ y_ptr ↦ y))) $$ [z y]
  · wp_apply wp_alias s x
    wp_if_destruct
    · unfold recv
      rw [ite_eq_right (by intro h; exact h.1 Hif)]
      iframe
    have hax : apart (GF := GF) (hG := hG) s x := Hif
    wp_apply wp_alias s y
    wp_if_destruct
    · unfold recv
      rw [ite_eq_right (by intro h; exact h.2 Hif)]
      iframe
    unfold recv
    rw [ite_eq_left ⟨hax, Hif⟩]
    iframe
  iintro %ret ⟨%hex, z, y⟩
  subst ret
  wp_auto
  wp_method_call
  wp_auto
  wp_apply make recv vs (x.len + y.len) (by word) (.inr (by word)) recv rfl rfl $$ [$Hs $Hsc]
    as %z ⟨%zs, Hz, Hzc, Ho, Hoc, %hz⟩
  ihave Hb := backing.make recv z vs (x.len + y.len)
    (by intro h; rw [(hz.2 h).1, (slice_prefix_len _ _).1]) $$ [$Ho $Hoc]
  ihave %lz := ownSlice_len $$ Hz
  have hl : zs.length = xs.length + ys.length := by word
  icases big_of_init $$ Hpkg with ⟨-, -, -, #Hthreshold, -, -⟩
  wp_auto
  wp_if_destruct
  · wp_apply wp_basicMul z x y zs xs ys dx dy (by word) (by omega) $$ [$Hz $Hx $Hy]
      as ⟨%out, Hz, Hx, Hy, %hv⟩
    wp_method_call
    wp_auto
    wp_apply norm z out $$ [$Hz $Hzc] as %r ⟨%rs, Hr, Hrc, %hr⟩
    icases Hret $$ Hx Hxc Hy Hyc with ⟨Horig, Hx, Hy⟩
    ihave Hb := backing.finish s recv z r ws' hr.1 $$ [$Horig $Hb]
    iapply HΦ
    iexists rs
    iframe
    ipureintro
    exact ⟨hr.2.2.1, hr.2.2.2.trans hv⟩
  obtain ⟨mul,kar⟩ := large (by word)
  ihave %wx := ownSlice_wf $$ Hx
  ihave %wy := ownSlice_wf $$ Hy
  ihave %wz := ownSlice_wf $$ Hz
  ihave %lx := ownSlice_len $$ Hx
  ihave %ly := ownSlice_len $$ Hy
  ihave %az := apart_owned z x zs xs dx $$ [$Hz $Hzc $Hx $Hxc]
  ihave %ay' := apart_owned z y zs ys dy $$ [$Hz $Hzc $Hy $Hyc]
  let k := W64 2 * y.len
  have hk : 0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z z.len := by unfold k; word
  have lk : sint.nat k = 2 * ys.length := by unfold k; word
  have ha : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z y.len ∧ sint.Z y.len ≤ sint.Z x.len := by word
  have cut := ownSlice_slice (GF := GF) _ _ x dx xs ha
  have lmid : subslice (sint.nat (W64 0)) (sint.nat y.len) xs = xs.take ys.length := by
    rw [subslice, show sint.nat (W64 0) = 0 from rfl, List.drop_zero, ← ly.1]
  have lk' : (zs.take (sint.nat k)).length = 2 * ys.length := by rw [List.length_take]; omega
  have ax' := apart_slice z x (W64 0) y.len (by word) az
  wp_if_destruct
  focus
    wp_apply wp_get as %ptr Hstack
    let loc := ptr
    have borrow := productLoan.owned (GF := GF) loc (W64 0) s x y xs ys a c recv z dx dy he
  rotate_left
  focus
    have borrow := loan Hif recv z dx dy he
    irename Hp => Hstack
    let loc := p
  rotate_left
  all_goals
    unfold lendStack at borrow
    icases borrow $$ Hstack with ⟨%b, %G, Htop, HG, %frame, Hclose⟩
    let F : IProp GF := iprop(G ∗ backing recv z ∗ ownSliceCap w64 z (DFrac.own 1) ∗
      ownSliceCap w64 x dx ∗ ownSliceCap w64 y dy)
    have fr := (frame.prefix_output k (zs.drop (sint.nat k)) hk).slice_left _ _ ha
    ihave HF : F $$ [HG Hb Hzc Hxc Hyc]
    · unfold F; iframe
    ihave Htop : (stackAfter loc b : IProp GF) $$ [Htop]
    · unfold stackAfter; ileft; iframe
    rw [ite_eq_left (by word)]
    wp_auto
    rw [ite_eq_left (by word)]
    wp_auto
    icases cut.1 $$ Hx with ⟨Hlo, Hmid, Hhi⟩
    icases (ownSlice_split_all k z _ zs hk).1 $$ Hz with ⟨Hz, Htail⟩
    wp_apply kar zs.length loc b _ _ _ y (zs.take (sint.nat k)) _ ys dx dy
      (by rw [lmid, List.length_take]; omega) lk' (by omega) (by word)
      (apart_slice _ z _ _ (by word) ax'.symm).symm
      (apart_slice _ z _ _ (by word) ay'.symm).symm fr
      $$ [$Htop $HF $Htail $Hlo $Hhi $Hz $Hmid $Hy]
      as ⟨%rs, Hstack, ⟨⟨HF, Htail⟩, Hlo, Hhi⟩, Hz, Hmid, Hy, %hval⟩
    rw [show sint.nat (W64 0) = 0 from rfl] at cut
    ihave Hx := cut.2 $$ [$Hlo $Hmid $Hhi]
    rw [lmid] at hval
    ihave %lr := ownSlice_len $$ Hz
    rw [(slice_prefix_len _ _).1] at lr
    wp_if_destruct


    focus
      rw [ite_eq_left (by word)]
      wp_auto
      wp_apply wp_slice_clear $$ Htail as Htail
      wp_apply wp_save_after wp_save loc b $$ Hstack as Hstack
      ihave Hz := combine_words z k rs _ lr.1 hk $$ [$Hz $Htail]
      let init := rs ++ List.replicate (zs.drop (sint.nat k)).length (W64 0)
      have cov := frame.borrow init
      have li : init.length = xs.length + ys.length := by
        simp only [init, List.length_append, List.length_replicate, List.length_drop]; omega
      have vi : natValue init = natValue (xs.take ys.length) * natValue ys := by
        unfold init; rw [natValue_pad]; exact hval
      ihave Hcov : (F ∗ z ↦* init ∗ x ↦*{dx} xs ∗ y ↦*{dy} ys : IProp GF) $$ [HF Hz Hx Hy]
      · unfold init F; iframe
      wp_apply wp_push_after wp_nat loc b _ k hk.1 (by unfold k; word) cov
        $$ [$Hstack $Hcov] as %t ⟨%ts, %sb, Ht, %ht, Htop, He, HF, Hz, Hx, Hy⟩
      ihave %lt := ownSlice_len $$ Ht
      ihave Hstack : (stackAfter loc sb : IProp GF) $$ [Htop]
      · unfold stackAfter; ileft; iframe
      wp_bind (App (App (App (Val doFor) _) _) _)
      iapply (wp_wand (Φ := fun ret => iprop(⌜ret = executeVal⌝ ∗ z_ptr ↦ z ∗ stackAfter loc sb ∗
          stackExtension b sb t ∗ F ∗ x ↦*{dx} xs ∗ y ↦*{dy} ys ∗ ∃ (out tmp : List w64),
          z ↦* out ∗ t ↦* tmp ∗ ⌜natValue out = natValue xs * natValue ys⌝)))
          $$ [i m n stk x y z t Hstack He HF Hz Hx Hy Ht]
      · have loop := wp_chunkLoop (mul (2*ys.length)) wp_addTo
          i_ptr m_ptr n_ptr stk_ptr x_ptr y_ptr z_ptr t_ptr loc b sb F z x y t init xs ys ts dx dy
          frame (by rw [ht.1, ht.2]) (by rw [lt.1, ht.1, lk]) (by omega) li vi
        unfold chunkLoop at loop
        iapply loop $$ Hpkg i m n stk x y z t Hstack He HF Hz Hx Hy Ht
      iintro %ret ⟨%hex, z, Hstack, He, HF, Hx, Hy, %out, %tmp, Hz, Ht, %ho⟩
      subst ret
      wp_auto
      first | rw (occs := .pos [3]) [method_unfold] | rw (occs := .pos [2]) [method_unfold]
      wp_auto
      icases HF with ⟨HG, Hb, Hzc, Hxc, Hyc⟩
      wp_apply norm z out $$ [$Hz $Hzc] as %r ⟨%ans, Hr, Hrc, %hr⟩
      ihave Hrel := release_extension b sb t tmp $$ [$He $Ht]
      wp_apply wp_release wp_restore loc b sb $$ [$Hstack $Hrel] as Hstack
      have value := hr.2.2.2.trans ho
    rotate_left
    focus
      have eq : ys.length = xs.length := by word
      rw [eq, List.take_length] at hval
      ihave Hz := combine_words z k rs _ lr.1 hk $$ [$Hz $Htail]
      rw [List.drop_eq_nil_of_le (show zs.length ≤ sint.nat k by omega), List.append_nil]
      first | rw (occs := .pos [2]) [method_unfold] | wp_method_call
      wp_auto
      icases HF with ⟨HG, Hb, Hzc, Hxc, Hyc⟩
      wp_apply norm z rs $$ [$Hz $Hzc] as %r ⟨%ans, Hr, Hrc, %hr⟩
      have value := hr.2.2.2.trans hval
    all_goals
      ihave Hstack := Hclose $$ Hstack HG
      icases Hret $$ Hx Hxc Hy Hyc with ⟨Horig, Hx, Hy⟩
      ihave Hb := backing.finish s recv z r ws' hr.1 $$ [$Horig $Hb]
      try wp_apply wp_free loc (W64 0) $$ [$Hstack]
      iapply HΦ
      iexists ans
      iframe
      ipureintro; exact ⟨hr.2.2.1, value⟩


theorem wp_magnitudeMulBackingAt
    (wp_alias : math.big.alias.spec (GF := GF) (hG := hG))
    (wp_make : nat.make.spec (GF := GF) (hG := hG))
    (wp_norm : nat.norm.spec (GF := GF) (hG := hG))
    (wp_mulAddWW : nat.mulAddWW.spec (GF := GF) (hG := hG))
    (wp_basicMul : basicMul.spec (GF := GF) (hG := hG))
    (wp_get : getStack.spec (GF := GF) (hG := hG))
    (wp_free : stack.free.spec (GF := GF) (hG := hG))
    (wp_save : stack.save.spec (GF := GF) (hG := hG))
    (wp_restore : stack.restore.spec (GF := GF) (hG := hG))
    (wp_nat : stack.nat.spec (GF := GF) (hG := hG))
    (wp_addTo : addTo.spec (GF := GF) (hG := hG))
    (p : Loc) (sn : w64) (s x y : GoSlice) (ws xs ys : List w64) (a c : Option DFrac)
    (ax : sameInput a s x ws xs) (ay : sameInput c s y ws ys)
    (large : 40 ≤ Min.min xs.length ys.length →
      (∀ N, fixedMul (GF := GF) (hG := hG) N) ∧ (∀ N, equalProduct (GF := GF) (hG := hG) N)) :
    magnitudeMulBackingAt (GF := GF) (hG := hG) p sn s x y ws xs ys a c := by
  have ordered := wp_mul_ordered wp_alias wp_make wp_norm wp_mulAddWW wp_basicMul
    wp_get wp_free wp_save wp_restore wp_nat wp_addTo
  have borrow : p ≠ null → productLoan p (optionalStack (GF := GF) p sn) s x y xs ys a c := by
    intro h; unfold optionalStack; rw [ite_eq_right h]; apply productLoan.owned
  have rev : p ≠ null → productLoan p (optionalStack (GF := GF) p sn) s y x ys xs c a := by
    intro h; unfold optionalStack; rw [ite_eq_right h]; apply productLoan.owned
  by_cases hord : ys.length ≤ xs.length
  · iintro %Φ ⟨#Hpkg, Hp, Hs, Hsc, Hx, Hy⟩ HΦ
    wp_apply ordered p _ s x y ws xs ys a c ax ay borrow hord (fun _ => large (by omega)) $$ [$Hp $Hs $Hsc $Hx $Hy]
      as %r ⟨%rs, Hp, Hb, Hr, Hrc, Hx, Hy, %hr⟩
    iapply HΦ; iexists rs; iframe; ipureintro; exact hr
  wp_start as ⟨Hp, Hs, Hsc, Hx, Hy⟩
  ihave %ix := productOperand.info s x ws xs a ax $$ [$Hs $Hx]
  ihave %iy := productOperand.info s y ws ys c ay $$ [$Hs $Hy]
  wp_auto
  wp_apply wp_with_defer as %defer Hdefer
  rw [decide_eq_true (show sint.Z x.len < sint.Z y.len by omega)]
  wp_auto
  wp_method_call
  wp_auto
  wp_apply ordered p _ s y x ws ys xs c a ay ax rev (by omega) (fun _ => large (by omega)) $$ [$Hp $Hs $Hsc $Hy $Hx]
    as %r ⟨%rs, Hp, Hb, Hr, Hrc, Hy, Hx, %hr⟩
  iapply HΦ
  iexists rs
  iframe
  ipureintro
  rw [Int.mul_comm]; exact hr

theorem wp_magnitudeMulBacking
    (mul : ∀ N, fixedMul (GF := GF) (hG := hG) N)
    (kar : ∀ N, equalProduct (GF := GF) (hG := hG) N)
    (wp_alias : math.big.alias.spec (GF := GF) (hG := hG))
    (wp_make : nat.make.spec (GF := GF) (hG := hG))
    (wp_norm : nat.norm.spec (GF := GF) (hG := hG))
    (wp_mulAddWW : nat.mulAddWW.spec (GF := GF) (hG := hG))
    (wp_basicMul : basicMul.spec (GF := GF) (hG := hG))
    (wp_get : getStack.spec (GF := GF) (hG := hG))
    (wp_free : stack.free.spec (GF := GF) (hG := hG))
    (wp_save : stack.save.spec (GF := GF) (hG := hG))
    (wp_restore : stack.restore.spec (GF := GF) (hG := hG))
    (wp_nat : stack.nat.spec (GF := GF) (hG := hG))
    (wp_addTo : addTo.spec (GF := GF) (hG := hG)) :
    magnitudeMulBacking (GF := GF) (hG := hG) := fun p sn s x y ws xs ys a c ax ay =>
  wp_magnitudeMulBackingAt wp_alias wp_make wp_norm wp_mulAddWW wp_basicMul wp_get wp_free wp_save
    wp_restore wp_nat wp_addTo p sn s x y ws xs ys a c ax ay (fun _ => ⟨mul,kar⟩)

theorem wp_magnitudeMulAt
    (wp_alias : math.big.alias.spec (GF := GF) (hG := hG))
    (wp_make : nat.make.spec (GF := GF) (hG := hG))
    (wp_norm : nat.norm.spec (GF := GF) (hG := hG))
    (wp_mulAddWW : nat.mulAddWW.spec (GF := GF) (hG := hG))
    (wp_basicMul : basicMul.spec (GF := GF) (hG := hG))
    (wp_get : getStack.spec (GF := GF) (hG := hG))
    (wp_free : stack.free.spec (GF := GF) (hG := hG))
    (wp_save : stack.save.spec (GF := GF) (hG := hG))
    (wp_restore : stack.restore.spec (GF := GF) (hG := hG))
    (wp_nat : stack.nat.spec (GF := GF) (hG := hG))
    (wp_addTo : addTo.spec (GF := GF) (hG := hG))
    (p : Loc) (sn : w64) (s x y : GoSlice) (ws xs ys : List w64) (a c : Option DFrac)
    (ax : sameInput a s x ws xs) (ay : sameInput c s y ws ys)
    (large : 40 ≤ Min.min xs.length ys.length →
      (∀ N, fixedMul (GF := GF) (hG := hG) N) ∧ (∀ N, equalProduct (GF := GF) (hG := hG) N)) :
    magnitudeMulAt (GF := GF) (hG := hG) p sn s x y ws xs ys a c := by
  have call := wp_magnitudeMulBackingAt wp_alias wp_make wp_norm wp_mulAddWW wp_basicMul
    wp_get wp_free wp_save wp_restore wp_nat wp_addTo
  iintro %Φ ⟨#Hpkg, Hp, Hs, Hsc, Hx, Hy⟩ HΦ
  wp_apply call p sn s x y ws xs ys a c ax ay large $$ [$Hp $Hs $Hsc $Hx $Hy]
    as %r ⟨%rs, Hp, -, Hr, Hrc, Hx, Hy, %hr⟩
  iapply HΦ; iexists rs; iframe; ipureintro; exact hr

theorem wp_magnitudeMul
    (mul : ∀ N, fixedMul (GF := GF) (hG := hG) N)
    (kar : ∀ N, equalProduct (GF := GF) (hG := hG) N)
    (wp_alias : math.big.alias.spec (GF := GF) (hG := hG))
    (wp_make : nat.make.spec (GF := GF) (hG := hG))
    (wp_norm : nat.norm.spec (GF := GF) (hG := hG))
    (wp_mulAddWW : nat.mulAddWW.spec (GF := GF) (hG := hG))
    (wp_basicMul : basicMul.spec (GF := GF) (hG := hG))
    (wp_get : getStack.spec (GF := GF) (hG := hG))
    (wp_free : stack.free.spec (GF := GF) (hG := hG))
    (wp_save : stack.save.spec (GF := GF) (hG := hG))
    (wp_restore : stack.restore.spec (GF := GF) (hG := hG))
    (wp_nat : stack.nat.spec (GF := GF) (hG := hG))
    (wp_addTo : addTo.spec (GF := GF) (hG := hG)) :
    magnitudeMul (GF := GF) (hG := hG) := fun p sn s x y ws xs ys a c ax ay =>
  wp_magnitudeMulAt wp_alias wp_make wp_norm wp_mulAddWW wp_basicMul wp_get wp_free wp_save
    wp_restore wp_nat wp_addTo p sn s x y ws xs ys a c ax ay (fun _ => ⟨mul,kar⟩)

omit package_sem in
theorem equalProduct_all
    (step : ∀ N, fixedMul (GF := GF) (hG := hG) N →
      equalProduct (GF := GF) (hG := hG) (N+1))
    (mul : ∀ N, fixedMul (GF := GF) (hG := hG) N) :
    ∀ N, equalProduct (GF := GF) (hG := hG) N := by
  intro N p b F z x y zs xs ys dx dy hxy hl hn
  exact step N (mul N) p b F z x y zs xs ys dx dy hxy hl (by omega)

end Perennial.math.big
