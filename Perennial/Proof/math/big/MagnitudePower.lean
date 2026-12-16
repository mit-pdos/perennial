/- Dispatching between binary, windowed and Montgomery exponentiation. -/
module

public import Perennial.Proof.math.big.PowerDispatch

@[expose] public section

noncomputable section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : math.big.Assumptions]

theorem exponent_drop_le (xs : List w64) (i : Nat) :
    (natValue (xs.drop i)).toNat ≤ (natValue xs).toNat := by
  induction i generalizing xs with
  | zero => simp
  | succ i ih =>
    cases xs with
    | nil => simp
    | cons x xs =>
      rw [List.drop_succ_cons, exponent_cons]
      have := ih xs
      omega

abbrev montgomeryPowerFor (P : Int → Prop) : Prop :=
  ∀ (p : Loc) (sn : w64) (s x y m : GoSlice) (ws xs ys ms : List w64) (dx dy dm : DFrac),
    natNormalized xs → natNormalized ms → natValue ms % 2 = 1 → P (natValue ms) →
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ optionalStack p sn ∗
        s ↦* ws ∗ ownSliceCap w64 s (DFrac.own 1) ∗ x ↦*{dx} xs ∗ y ↦*{dy} ys ∗ m ↦*{dm} ms }}
      (App (App (App (App (Val (s @!! nat.ty @!! go!"expNNMontgomery")) (Val #p)) (Val #x))
        (Val #y)) (Val #m))
    {{ (r : GoSlice), RET #r; ∃ rs : List w64, optionalStack p sn ∗
        x ↦*{dx} xs ∗ y ↦*{dy} ys ∗ m ↦*{dm} ms ∗ r ↦* rs ∗ ownSliceCap w64 r (DFrac.own 1) ∗
        ⌜natNormalized rs ∧ natValue rs = natValue xs ^ (natValue ys).toNat % natValue ms⌝ }}

abbrev evenPowerFor (P : Int → Prop) : Prop :=
  ∀ (p : Loc) (sn : w64) (s x y m : GoSlice) (ws xs ys ms : List w64) (dx dy dm : DFrac),
    natNormalized xs → natNormalized ys → natNormalized ms →
    0 < natValue ms → natValue ms % 2 = 0 →
    natValue ms ≠ 2^(natValue ms).trailingZeros → P (natValue xs) → P (natValue ms) →
    magnitudePowerBelow (GF := GF) (hG := hG) P (natValue ms).toNat →
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ optionalStack p sn ∗
       s ↦* ws ∗ ownSliceCap w64 s (DFrac.own 1) ∗ x ↦*{dx} xs ∗ ownSliceCap w64 x dx ∗
       y ↦*{dy} ys ∗ ownSliceCap w64 y dy ∗ m ↦*{dm} ms }}
      (App (App (App (App (Val (s @!! nat.ty @!! go!"expNNMontgomeryEven")) (Val #p)) (Val #x))
        (Val #y)) (Val #m))
    {{ (r : GoSlice), RET #r; ∃ rs : List w64, optionalStack p sn ∗
       r ↦* rs ∗ ownSliceCap w64 r (DFrac.own 1) ∗ x ↦*{dx} xs ∗ ownSliceCap w64 x dx ∗
       y ↦*{dy} ys ∗ ownSliceCap w64 y dy ∗ m ↦*{dm} ms ∗
       ⌜natNormalized rs ∧ natValue rs = natValue xs ^ (natValue ys).toNat % natValue ms⌝ }}

abbrev windowPowerFor (Q : Int → Prop) : Prop :=
  ∀ (p : Loc) (sn : w64) (s x y : GoSlice) (ws xs ys : List w64) (dx dy : DFrac) (u : w64),
    natNormalized xs → xs ≠ [] → natNormalized ys → 1 < ys.length →
    0 < u.toNat → u.toNat + 63 < 2^64 → Q (2^u.toNat) →
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ ownStack p sn ∗
        s ↦* ws ∗ ownSliceCap w64 s (DFrac.own 1) ∗ x ↦*{dx} xs ∗ ownSliceCap w64 x dx ∗ y ↦*{dy} ys }}
      (App (App (App (App (Val (s @!! nat.ty @!! go!"expNNWindowed")) (Val #p)) (Val #x))
        (Val #y)) (Val #u))
    {{ (r : GoSlice), RET #r; ∃ rs : List w64, ownStack p sn ∗
        x ↦*{dx} xs ∗ ownSliceCap w64 x dx ∗ y ↦*{dy} ys ∗ r ↦* rs ∗ ownSliceCap w64 r (DFrac.own 1) ∗
        ⌜natNormalized rs ∧ natValue rs = natValue xs ^ (natValue ys).toNat % 2^u.toNat⌝ }}

abbrev magnitudePowerFor (P : Int → Prop) : Prop :=
  ∀ (p : Loc) (sn : w64) (s x y m : GoSlice) (ws xs ys ms : List w64) (dx dy dm : DFrac)
    (slow : Bool), natNormalized xs → natNormalized ys → natNormalized ms →
    BinaryBound P (natValue xs) (natValue ms) (natValue ys).toNat →
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ optionalStack p sn ∗
       powerBuffer s x y ws ∗ x ↦*{dx} xs ∗ ownSliceCap w64 x dx ∗
       y ↦*{dy} ys ∗ ownSliceCap w64 y dy ∗ m ↦*{dm} ms }}
      (App (App (App (App (App (Val (s @!! nat.ty @!! go!"expNN")) (Val #p)) (Val #x))
        (Val #y)) (Val #m)) (Val #slow))
    {{ (r : GoSlice), RET #r; ∃ rs : List w64, optionalStack p sn ∗
       r ↦* rs ∗ ownSliceCap w64 r (DFrac.own 1) ∗ x ↦*{dx} xs ∗ ownSliceCap w64 x dx ∗
       y ↦*{dy} ys ∗ ownSliceCap w64 y dy ∗ m ↦*{dm} ms ∗
       ⌜natNormalized rs ∧ natValue rs = natValue xs ^ (natValue ys).toNat % natValue ms⌝ }}

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 4096 in
theorem wp_magnitudePowerFor {P : Int → Prop}
    (down : ∀ x y, x ≤ y → P y → P x)
    (mul : binaryMul (GF := GF) (hG := hG) P)
    (sqr : binarySqr (GF := GF) (hG := hG) P)
    (div : magnitudeDivFor (GF := GF) (hG := hG) P)
    (rem : magnitudeRemFor (GF := GF) (hG := hG) P)
    (evenPath : evenPowerFor (GF := GF) (hG := hG) P)
    (window : windowPowerFor (GF := GF) (hG := hG) P)
    (make : nat.make.spec (GF := GF) (hG := hG))
    (setWord : nat.setWord.spec (GF := GF) (hG := hG))
    (set : nat.set.spec (GF := GF) (hG := hG))
    (montgomery : montgomeryPowerFor (GF := GF) (hG := hG) P)
    (norm : nat.norm.spec (GF := GF) (hG := hG))
    (isPow2 : nat.isPow2.spec (GF := GF) (hG := hG))
    (alias_spec : alias.spec (GF := GF) (hG := hG))
    (get : getStack.spec (GF := GF) (hG := hG))
    (free : stack.free.spec (GF := GF) (hG := hG))
    (count : nlz.spec (GF := GF) (hG := hG)) :
    ∀ limit, magnitudePowerBelow (GF := GF) (hG := hG) P limit := by
  intro limit
  induction limit using Nat.strongRecOn with
  | ind limit ih =>
  intro p sn recv x y m orig xs ys ms dx dy dm slow nx ny nm lt size
  wp_start as ⟨Hp, Hbuf, Hx, Hxc, Hy, Hyc, Hm⟩
  ihave %lx := ownSlice_len $$ Hx
  ihave %ly := ownSlice_len $$ Hy
  ihave %lm := ownSlice_len $$ Hm
  ihave %bm := words_bound _ _ _ $$ Hm
  unfold maxAddr at bm
  wp_auto
  wp_apply wp_with_defer as %defer Hdefer
  wp_apply alias_spec recv x
  wp_bind (If _ _ _)
  iapply (wp_wand (Φ := fun ret => iprop(⌜ret = executeVal⌝ ∗ y_ptr ↦ y ∗
      ∃ (s : GoSlice) (ws : List w64), z_ptr ↦ s ∗ s ↦* ws ∗ ownSliceCap w64 s (DFrac.own 1))))
      $$ [Hbuf z y]
  · wp_if_destruct
    · iframe y
      iexists slice.nil, ([] : List w64)
      iframe z; isplitr
      · iapply ownSlice_nil
      iapply ownSliceCap_nil
    have ax := Hif
    wp_apply alias_spec recv y
    wp_if_destruct
    · iframe y
      iexists slice.nil, ([] : List w64)
      iframe z; isplitr
      · iapply ownSlice_nil
      iapply ownSliceCap_nil
    iframe y
    iexists recv,orig
    iframe z
    iunfold powerBuffer at Hbuf
    icases Hbuf with (H | %ha)
    · iexact H
    rcases ha with ⟨rfl | rfl,h⟩
    · exact False.elim (ax ⟨h,h,rfl⟩)
    exact False.elim (Hif ⟨h,h,rfl⟩)
  iintro %ret ⟨%hr,y,%s,%ws,z,Hs,Hsc⟩
  subst ret
  wp_auto
  have test := wp_testOne (GF := GF) m_ptr m ms dm nm
  unfold testOne at test
  wp_apply test $$ [$m $Hm] as ⟨m,Hm⟩
  wp_if_destruct
  · wp_method_call
    wp_auto
    wp_apply setWord s ws (W64 0) $$ [$Hs $Hsc] as %r ⟨Hr,Hrc,-⟩
    iapply HΦ; iexists _; iframe; ipureintro
    simp [natValue, natNormalized, Hif]
  have one : (1 : _root_.Int) % natValue ms = 1 := by
    have h := natValue_nonneg ms
    by_cases hz : natValue ms = 0
    · simp [hz]
    exact Int.emod_eq_of_lt (by decide) (by omega)
  wp_if_destruct
  · have he := List.eq_nil_of_length_eq_zero (show ys.length = 0 by word)
    wp_method_call
    wp_auto
    wp_apply setWord s ws (W64 1) $$ [$Hs $Hsc] as %r ⟨Hr,Hrc,-⟩
    iapply HΦ; iexists _; iframe; ipureintro
    simp [he, natValue, natNormalized, one]; rfl
  have py := natValue_pos ys (by rintro rfl; simp at ly; word) ny
  wp_if_destruct
  · have he := List.eq_nil_of_length_eq_zero (show xs.length = 0 by word)
    wp_method_call
    wp_auto
    wp_apply setWord s ws (W64 0) $$ [$Hs $Hsc] as %r ⟨Hr,Hrc,-⟩
    iapply HΦ; iexists _; iframe; ipureintro
    rw [show (natValue ys).toNat = ((natValue ys).toNat - 1) + 1 by omega, Int.pow_succ]; simp [he,natValue,natNormalized]
  have test := wp_testOne (GF := GF) x_ptr x xs dx nx
  unfold testOne at test
  wp_apply test $$ [$x $Hx] as ⟨x,Hx⟩
  wp_if_destruct
  · wp_method_call
    wp_auto
    wp_apply setWord s ws (W64 1) $$ [$Hs $Hsc] as %r ⟨Hr,Hrc,-⟩
    iapply HΦ; iexists _; iframe; ipureintro
    simp [Hif, natValue, natNormalized, one, Int.one_pow]; rfl
  have testY := wp_testOne (GF := GF) y_ptr y ys dy ny
  unfold testOne at testY
  wp_apply testY $$ [$y $Hy] as ⟨y,Hy⟩
  by_cases direct : natValue ys = 1 ∧ m.len = W64 0
  · rw [decide_eq_true direct.1]
    wp_auto
    rw [decide_eq_true direct.2]
    wp_auto
    wp_method_call
    wp_auto
    have call := set s ws x xs (some dx) (by simp [sameInput]) s rfl rfl
    simp only [operand] at call
    wp_apply call $$ [$Hs $Hsc $Hx] as %r ⟨Hr,Hrc,-,Hx⟩
    iapply HΦ; iexists _; iframe; ipureintro
    have he := List.eq_nil_of_length_eq_zero (show ms.length = 0 by have := direct.2; word)
    simp [nx, he, direct.1, natValue, Int.pow_one]
  wp_bind (If _ _ _)
  iapply (wp_wand (Φ := fun ret => iprop(⌜ret = executeVal⌝ ∗ m_ptr ↦ m))) $$ [m]
  · wp_if_destruct
    · rw [decide_eq_false (show m.len ≠ W64 0 from fun h => direct ⟨Hif,h⟩)]
      wp_auto; iframe; ipureintro; rfl
    iframe
  iintro %ret ⟨%hr,m⟩
  subst ret
  wp_auto
  wp_bind (If _ _ _)
  iapply (wp_wand (Φ := fun ret => iprop(⌜ret = executeVal⌝ ∗ ∃ (ptr : Loc) (len : w64) (f : GoFunc),
    stk_ptr ↦ ptr ∗ ownStack ptr len ∗ defer ↦ f ∗ ⌜powerCleanup (GF := GF) p ptr sn len f⌝))) $$ [stk Hp Hdefer]
  · wp_if_destruct
    · wp_apply get as %ptr Hp'
      isplit; · ipureintro; rfl
      iexists ptr, W64 0, freeLater (GF := GF) ptr
      iframe; ipureintro; simp [powerCleanup]
    iunfold optionalStack at Hp
    rw [ite_eq_right Hif]
    isplit; · ipureintro; trivial
    iexists p, sn, func.mk BAnon BAnon #()
    iframe; ipureintro; simp [powerCleanup]
  iintro %ret ⟨%hr,%ptr,%len,%f,stk,Hp,Hdefer,%clean⟩
  subst ret
  ihave %present := stack_present ptr len $$ Hp
  wp_auto
  wp_apply testY $$ [$y $Hy] as ⟨y,Hy⟩
  wp_if_destruct

  · have ne : ms ≠ [] := by
      rintro rfl
      apply direct
      exact ⟨by assumption,by simp at lm; word⟩
    wp_method_call
    wp_auto
    wp_apply rem ptr len s x m ws xs ms dx dm nx nm ne size.modulus $$ [$Hp $Hs $Hsc $Hx $Hxc $Hm]
      as %r ⟨%rs,Hp,Hr,Hrc,Hx,Hxc,Hm,%h⟩
    wp_apply wp_powerCleanup free p ptr sn len f clean $$ [$Hp] as Hp
    iapply HΦ; iexists _; iframe; ipureintro
    simpa [Hif, Int.pow_one] using h
  have ey := Hif
  by_cases fast : m.len ≠ W64 0 ∧ sint.Z (W64 1) < sint.Z y.len ∧ slow = false
  · rw [decide_eq_false fast.1]
    wp_auto
    wp_method_call
    wp_auto
    wp_apply wp_make_owned make s ws m.len lm.2 (.inr (by omega)) s rfl rfl $$ [$Hs $Hsc] as
      %z ⟨%zs, Hz, Hzc, -, -, %hz⟩
    rw [decide_eq_true fast.2.1]
    wp_auto
    rw [fast.2.2]
    wp_auto
    have ne : ms ≠ [] := by rintro rfl; apply fast.1; simp at lm; word
    obtain ⟨a,l,rfl⟩ := List.exists_cons_of_ne_nil ne
    rw [ite_eq_left (by simp at lm; word)]
    wp_apply wp_load_slice_index m (sint.Z (W64 0)) (a::l) dm a (by decide) $$ [Hm] as Hm
    · iframe; ipureintro; rfl
    wp_if_destruct
    · have odd : natValue (a::l) % 2 = 1 := by rw [low_word_mod_two]; word
      wp_method_call
      wp_auto
      have call := montgomery ptr len z x y m
        zs xs ys (a::l) dx dy dm nx nm odd size.modulus
      simp only [optionalStack, present, ↓reduceIte] at call
      wp_apply call $$ [$Hp $Hz $Hzc $Hx $Hy $Hm] as %r ⟨%rs,Hp,Hx,Hy,Hm,Hr,Hrc,%h⟩
      wp_apply wp_powerCleanup free p ptr sn len f clean $$ [$Hp] as Hp
      iapply HΦ; iexists _; iframe; ipureintro; exact h
    have even : natValue (a::l) % 2 = 0 := by
      have h := low_word_mod_two a l
      have hne : uint.Z (a &&& W64 1) ≠ 1 := by word
      omega
    wp_method_call
    wp_auto
    wp_apply isPow2 m (a::l) dm nm ne $$ [$Hm] as %n %ok ⟨Hm,%ho,%hn⟩
    wp_if_destruct
    · have np := mt ho.mpr (by decide : ¬ false = true)
      wp_method_call
      wp_auto
      have call := evenPath ptr len
        z x y m zs xs ys (a::l) dx dy dm nx ny nm (natValue_pos _ ne nm) even np
        size.base size.modulus (ih _ lt)
      simp only [optionalStack, present, ↓reduceIte] at call
      wp_apply call $$ [$Hp $Hz $Hzc $Hx $Hxc $Hy $Hyc $Hm] as %r ⟨%rs,Hp,Hr,Hrc,Hx,Hxc,Hy,Hyc,Hm,%h⟩
      wp_apply wp_powerCleanup free p ptr sn len f clean $$ [$Hp] as Hp
      iapply HΦ; iexists _; iframe; ipureintro; exact h
    simp only [↓reduceIte] at hn
    have pow : natValue (a::l) = 2^n.toNat := by
      rw [show n.toNat = (natValue (a::l)).trailingZeros by word]; exact ho.mp rfl
    have pos : 0 < n.toNat := by
      apply Nat.lt_of_not_ge; intro he
      rw [show n.toNat = 0 by omega, Int.pow_zero] at pow
      omega
    have bound : n.toNat + 63 < 2^64 := by
      have ub := natValue_lt_radix (a::l)
      change natValue (a::l) < ((2 : _root_.Int)^64)^(a::l).length at ub
      rw [← Int.pow_mul] at ub
      have hnlt : n.toNat < 64 * (a::l).length := by
        apply Nat.lt_of_not_ge; intro h
        have le : (2 : _root_.Int)^(64*(a::l).length) ≤ 2^n.toNat := by
          exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) h
        omega
      word
    wp_method_call
    wp_auto
    wp_apply window ptr len
      z x y zs xs ys dx dy n nx (by rintro rfl; simp at lx; word) ny (by have := fast.2.1; word)
      pos bound (pow ▸ size.modulus) $$ [$Hp $Hz $Hzc $Hx $Hxc $Hy] as %r ⟨%rs,Hp,Hx,Hxc,Hy,Hr,Hrc,%h⟩
    wp_apply wp_powerCleanup free p ptr sn len f clean $$ [$Hp] as Hp
    iapply HΦ; iexists _; iframe; ipureintro; rw [pow]; exact h
  wp_bind (If _ _ _)
  iapply (wp_wand (Φ := fun ret => iprop(⌜ret = executeVal⌝ ∗ ∃ (z : GoSlice) (zs : List w64),
    z_ptr ↦ z ∗ z ↦* zs ∗ ownSliceCap w64 z (DFrac.own 1) ∗ y_ptr ↦ y ∗ m_ptr ↦ m))) $$ [z Hs Hsc y m slow]
  · wp_if_destruct
    · isplit; · ipureintro; trivial
      iexists s,ws; iframe
    · wp_method_call
      wp_auto
      wp_apply wp_make_owned make s ws m.len lm.2 (.inr (by omega)) s rfl rfl $$ [$Hs $Hsc] as
        %z ⟨%zs, Hz, Hzc, -, -, %hz⟩
      wp_if_destruct
      · have hf : slow = true := by cases slow <;> first | rfl | exact False.elim (fast ⟨by assumption,Hif,rfl⟩)
        rw [hf]
        wp_auto
        isplit; · ipureintro; rfl
        iexists z,zs; iframe
      isplit; · ipureintro; trivial
      iexists z,zs; iframe
  iintro %ret ⟨%hr,%z,%zs,z,Hz,Hzc,y,m⟩
  subst ret
  wp_auto
  wp_method_call
  wp_auto
  have call := set z zs x xs (some dx) (by simp [sameInput]) z rfl rfl
  simp only [operand] at call
  wp_apply call $$ [$Hz $Hzc $Hx] as %result ⟨Hz,Hzc,-,Hx⟩
  rcases List.eq_nil_or_concat ys with he | ⟨lower,d,he⟩
  · rw [he,natValue] at py; omega
  rw [List.concat_eq_append] at he
  subst ys
  have hd : d ≠ W64 0 := by simpa [natNormalized] using ny
  simp only [List.length_append, List.length_cons, List.length_nil] at ly
  rw [ite_eq_left (by word)]
  wp_apply wp_load_slice_index y (sint.Z (y.len - W64 1)) (lower ++ [d]) dy d (by word) $$ [Hy] as Hy
  · iframe; ipureintro; rw [show (sint.Z (y.len - W64 1)).toNat = lower.length by word]; simp
  wp_apply count d as %shift %hc
  have hs := hc.resolve_left (fun h => hd h.1)
  have scan := BinaryScan.start d shift hs
  let width := W64 64 - (shift + W64 1)
  rw [show 64 - (shift+W64 1).toNat = width.toNat by unfold width; word] at scan
  ihave H : binaryState z_ptr zz_ptr q_ptr r_ptr (natValue xs) (natValue ms) 1 $$ [z zz q r Hz Hzc]
  · unfold binaryState
    iexists result,slice.nil,slice.nil,slice.nil,xs,[],[],[]
    iframe
    isplitl []; · iapply ownSlice_nil
    isplitl []; · iapply ownSliceCap_nil
    isplitl []; · iapply ownSlice_nil
    isplitl []; · iapply ownSliceCap_nil
    isplitl []; · iapply ownSlice_nil
    isplitl []; · iapply ownSliceCap_nil
    ipureintro; simp [nx, Int.pow_one]
  have loop := wp_binaryLoopFor down mul sqr div true j_ptr w_ptr stk_ptr x_ptr m_ptr z_ptr zz_ptr q_ptr
    r_ptr v_ptr ptr len x m xs ms dx dm (d <<< (shift+W64 1)) width 1 d.toNat nx nm
    (by unfold width; word) scan (size.prefix (by
      have := exponent_drop_le (lower ++ [d]) lower.length
      rw [List.drop_left,exponent_cons] at this
      simpa [natValue] using this))
  unfold binaryLoop binaryCond binaryBody binaryWidth at loop
  simp only [optionalStack, present, ↓reduceIte] at loop
  wp_bind (App (App (App (Val doFor) _) _) _)
  iapply (wp_wand (Φ := fun ret => iprop(⌜ret = executeVal⌝ ∗ ∃ u : w64, ownStack ptr len ∗
    stk_ptr ↦ ptr ∗ x_ptr ↦ x ∗ m_ptr ↦ m ∗ v_ptr ↦ u ∗ x ↦*{dx} xs ∗ ownSliceCap w64 x dx ∗
    m ↦*{dm} ms ∗ binaryState z_ptr zz_ptr q_ptr r_ptr (natValue xs) (natValue ms) d.toNat)))
    $$ [j w stk x m v Hp Hx Hxc Hm H]
  · iapply loop $$ [Hp stk x m v Hx Hxc Hm j w H]
    · unfold width; iframe Hpkg; iframe
    iintro !> Hout; iframe; ipureintro; rfl
  iintro %ret ⟨%hr,%u,Hp,stk,x,m,v,Hx,Hxc,Hm,H⟩
  subst ret
  wp_auto


  let words := lower ++ [d]
  let power := fun k : Nat => (natValue (words.drop k)).toNat
  let state := binaryState (GF := GF) z_ptr zz_ptr q_ptr r_ptr (natValue xs) (natValue ms)
  ihave HI : (∃ (idx old : w64),
    "i" ∷ i_ptr ↦ idx ∗ "y" ∷ y_ptr ↦ y ∗ "Hy" ∷ y ↦*{dy} words ∗ "v" ∷ v_ptr ↦ old ∗
    "Hp" ∷ ownStack ptr len ∗ "stk" ∷ stk_ptr ↦ ptr ∗ "x" ∷ x_ptr ↦ x ∗ "m" ∷ m_ptr ↦ m ∗
    "Hx" ∷ x ↦*{dx} xs ∗ "Hxc" ∷ ownSliceCap w64 x dx ∗ "Hm" ∷ m ↦*{dm} ms ∗
    "H" ∷ state (power (sint.Z idx + 1).toNat) ∗
    "%hi" ∷ ⌜-1 ≤ sint.Z idx ∧ sint.Z idx < words.length ∧ 0 < power (sint.Z idx + 1).toNat⌝ : IProp GF)
    $$ [i y Hy v Hp stk x m Hx Hxc Hm H]
  · iexists (y.len-W64 2), u
    have start : power (sint.Z (y.len-W64 2) + 1).toNat = d.toNat := by
      unfold power words
      rw [show (sint.Z (y.len-W64 2) + 1).toNat = lower.length by word, List.drop_left, exponent_cons]
      simp [natValue]
    rw [start]
    unfold state words
    iframe
    ipureintro; simp only [List.length_append,List.length_cons,List.length_nil]; word
  wp_for HI
  by_cases more : sint.Z (W64 0) ≤ sint.Z idx
  · rw [decide_eq_true more, ite_eq_left rfl]
    wp_auto
    have hlen : words.length = lower.length + 1 := by simp [words]
    have inRange : 0 ≤ sint.Z idx ∧ sint.Z idx < sint.Z y.len := by word
    have iy : sint.nat idx < words.length := by word
    rw [ite_eq_left inRange]
    wp_apply wp_load_slice_index y (sint.Z idx) words dy words[sint.nat idx] inRange.1 $$ [Hy] as Hy
    · iframe; ipureintro; exact List.getElem?_eq_getElem iy
    let high := power (sint.Z idx + 1).toNat
    have step : power (sint.nat idx) = high * 2^64 + words[sint.nat idx].toNat := by
      unfold high power
      rw [List.drop_eq_getElem_cons iy, exponent_cons, show (sint.Z idx + 1).toNat = sint.nat idx + 1 by word]
    have loop := wp_binaryLoopFor down mul sqr div false j_ptr w_ptr stk_ptr x_ptr m_ptr z_ptr zz_ptr q_ptr
      r_ptr v_ptr ptr len x m xs ms dx dm words[sint.nat idx] (W64 64) high (power (sint.nat idx)) nx nm
      (by decide) (by rw [step]; exact BinaryScan.wordStart high _ hi.2.2)
      (size.prefix (exponent_drop_le words _))
    unfold binaryLoop binaryCond binaryBody binaryWidth at loop
    simp only [optionalStack, present, Bool.false_eq_true, ↓reduceIte] at loop
    iapply loop $$ [Hp stk x m v Hx Hxc Hm j H]
    · unfold state high; iframe Hpkg; iframe
    iintro !> ⟨%next,Hp,stk,x,m,v,Hx,Hxc,Hm,H⟩
    wp_for_post
    iframe
    iexists (idx-W64 1), next
    rw [show (sint.Z (idx-W64 1)+1).toNat = sint.nat idx by word]
    unfold state
    iframe
    ipureintro
    have pos : 0 < high := hi.2.2
    rw [show sint.Z (idx-W64 1) = sint.Z idx-1 by word]
    exact ⟨by omega, by omega, by rw [step]; omega⟩
  rw [decide_eq_false more, ite_eq_right (by decide), ite_eq_right (by decide)]
  rw [show (sint.Z idx + 1).toNat = 0 by word]
  unfold state power words binaryState
  rw [List.drop_zero]
  icases H with ⟨%acc,%tmp,%qa,%ra,%accs,%ts,%qs,%rs,z,zz,q,r,Hacc,Haccc,-,-,-,-,-,-,%hacc⟩
  wp_auto
  wp_method_call
  wp_auto
  wp_apply wp_norm_owned norm acc accs $$ [$Hacc $Haccc] as %ans ⟨%out,Hr,Hrc,%hr⟩
  wp_apply wp_powerCleanup free p ptr sn len f clean $$ [$Hp] as Hp
  iapply HΦ; iexists _; iframe; ipureintro
  exact ⟨hr.2.2.1,hr.2.2.2.trans (hacc.2.2.1 (by omega))⟩



theorem wp_magnitudePower
    (inverse : signedInverse (GF := GF) (hG := hG))
    (mul : magnitudeMul (GF := GF) (hG := hG))
    (sqr : magnitudeSqr (GF := GF) (hG := hG))
    (smul : stackProduct (GF := GF) (hG := hG) (fun _ => True))
    (ssqr : stackSquare (GF := GF) (hG := hG) (fun _ => True))
    (div : magnitudeDiv (GF := GF) (hG := hG))
    (rem : magnitudeRem (GF := GF) (hG := hG))
    (make : nat.make.spec (GF := GF) (hG := hG))
    (setWord : nat.setWord.spec (GF := GF) (hG := hG))
    (set : nat.set.spec (GF := GF) (hG := hG))
    (lsh : nat.lsh.spec (GF := GF) (hG := hG))
    (rsh : nat.rsh.spec (GF := GF) (hG := hG))
    (montgomery : nat.montgomery.spec (GF := GF) (hG := hG))
    (cmp : nat.cmp.spec (GF := GF) (hG := hG))
    (add : nat.add.spec (GF := GF) (hG := hG))
    (sub : nat.sub.spec (GF := GF) (hG := hG))
    (subMod2N : nat.subMod2N.spec (GF := GF) (hG := hG))
    (trunc : nat.trunc.spec (GF := GF) (hG := hG))
    (norm : nat.norm.spec (GF := GF) (hG := hG))
    (trailingZeroBits : nat.trailingZeroBits.spec (GF := GF) (hG := hG))
    (isPow2 : nat.isPow2.spec (GF := GF) (hG := hG))
    (alias_spec : alias.spec (GF := GF) (hG := hG))
    (get : getStack.spec (GF := GF) (hG := hG))
    (free : stack.free.spec (GF := GF) (hG := hG))
    (save : stack.save.spec (GF := GF) (hG := hG))
    (alloc : stack.nat.spec (GF := GF) (hG := hG))
    (restore : stack.restore.spec (GF := GF) (hG := hG))
    (count : nlz.spec (GF := GF) (hG := hG)) :
    ∀ limit, magnitudePower (GF := GF) (hG := hG) limit := by
  intro limit
  have step := wp_magnitudePowerFor (P := fun _ => True)
    (by simp)
    (fun p n z a b zs as' bs da db ha hb _ _ => mul p n z a b zs as' bs da db ha hb)
    (fun p n z a zs as' da ha _ _ => sqr p n z a zs as' da ha)
    (magnitudeDiv.unrestricted div)
    (fun p sn t x m ts xs ms dx dm nx nm ne _ => rem p sn t x m ts xs ms dx dm nx nm ne)
    (wp_evenPowerFor (P := fun _ => True) (by simp)
      (fun s g n ws gs ns nw ng nn hg hn hcop _ =>
        wp_magnitudeInverse inverse s g n ws gs ns nw ng nn hg hn hcop)
      (fun p n z a b zs as' bs da db ha hb _ _ => mul p n z a b zs as' bs da db ha hb)
      trailingZeroBits lsh rsh set subMod2N trunc add)
    (wp_windowedPower (P := fun _ => True) (by simp) smul ssqr setWord set trunc norm save alloc restore)
    make setWord set
    (fun p sn s x y m ws xs ys ms dx dy dm nx nm odd _ =>
      wp_montgomeryPower div make setWord lsh montgomery cmp sub norm p sn
        s x y m ws xs ys ms dx dy dm nx nm odd)
    norm isPow2 alias_spec get free count
  intro p sn recv x y m orig xs ys ms dx dy dm slow nx ny nm lt
  exact step limit p sn recv x y m orig xs ys ms dx dy dm slow nx ny nm lt ⟨trivial,trivial,by simp⟩

end Perennial.math.big
