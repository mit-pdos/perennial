/- Lehmer's algorithm on nonzero inputs. -/
module

public import Perennial.Proof.math.big.OptionalInt
public import Perennial.Proof.math.big.EuclidUpdate
public import Perennial.Proof.math.big.FixedArgument
public import Perennial.Proof.math.big.GcdWords
public import Perennial.Spec.math.big.mulW
public import Perennial.Proof.math.big.Arithmetic
public import Perennial.Proof.math.big.EuclideanDivision
public import Perennial.Spec.math.big.Int__Set
public import Perennial.Spec.math.big.Int__Abs
public import Perennial.Spec.math.big.Int__SetInt64
public import Perennial.Spec.math.big.lehmerSimulate
public import Perennial.Spec.math.big.lehmerUpdate

@[expose] public section

noncomputable section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

theorem magnitude_header (p : Loc) (x : Int) (h : 0 ≤ x) :
    (ownInt p x : IProp GF) ⊢ ∃ e : Int', p ↦ e ∗ (p ↦ e -∗ ownInt p x) ∗
      ⌜sint.Z (W64 0) < sint.Z e.abs'.len ↔ 0 < x⌝ ∗
      ⌜sint.Z (W64 1) < sint.Z e.abs'.len ↔ 2^64 ≤ x⌝ := by
  unfold ownInt
  iintro ⟨%e, %ws, Hp, Hw, Hc, %hx⟩
  ihave %hw := ownSlice_len $$ Hw
  have he : x = natValue ws := by
    have := natValue_nonneg ws
    have hv := hx.1
    split at hv <;> omega
  iexists e
  iframe Hp
  isplitl
  · iintro Hp
    iexists e, ws
    iframe
    ipureintro; exact hx
  isplitr
  · ipureintro
    by_cases hz : ws = []
    · subst ws
      have : x = 0 := he
      simp only [List.length_nil] at hw
      word
    have := natValue_pos ws hz hx.2.1
    have : 0 < ws.length := by cases ws <;> simp at hz ⊢
    word
  ipureintro
  have hl : sint.Z (W64 1) < sint.Z e.abs'.len ↔ 1 < ws.length := by word
  have := natValue_lt_word ws hx.2.1
  omega

theorem single_word (p : Loc) (x : Int) (h : 0 < x) (small : x < 2^64) :
    (ownInt p x : IProp GF) ⊢ ∃ (e : Int') (w : w64), p ↦ e ∗ e.abs' ↦* [w] ∗
      (∀ v : w64, ⌜0 < uint.Z v⌝ -∗ p ↦ e -∗ e.abs' ↦* [v] -∗ ownInt p (uint.Z v)) ∗
      ⌜x = uint.Z w⌝ := by
  unfold ownInt
  iintro ⟨%e, %ws, Hp, Hw, Hc, %hx⟩
  have hn := natValue_nonneg ws
  have hv := hx.1
  have hs : e.neg' = false := by split at hv <;> simp_all; omega
  simp only [hs, Bool.false_eq_true, ↓reduceIte] at hv
  obtain ⟨w, rfl⟩ := natValue_one_word ws (by intro h'; subst ws; exact (by omega : x ≠ 0) hv)
    hx.2.1 (by omega)
  iexists e, w
  iframe Hp Hw
  isplitl
  · iintro %v %hpos Hp Hw
    iexists e, [v]
    iframe
    ipureintro
    have hne : v ≠ 0#64 := by word
    simp [hs, natValue, natNormalized, hne]
  ipureintro; simpa [natValue] using hv

theorem arithmetic_signed_right (p q : Loc) (x y : Int) :
    (ownInt q x ∗ signedInt p y : IProp GF) ⊢ arithmeticInputs p q p x y (ownInt q x) := by
  unfold signedInt arithmeticInputs ownInt
  iintro ⟨⟨%b, %xs, Hq, Hx, Hxc, %hx⟩, %a, %ws, Hp, Hw, Hwc, %hy⟩
  iexists a, b, a, ws, xs, ws, some (DFrac.own 1), none, DFrac.own 1, DFrac.own 1
  simp only [operand]
  iframe Hq Hp Hw Hwc Hx
  isplitr
  · ipureintro; trivial
  isplitl
  · iintro Hq Hp
    iframe Hp
    iintro Hx _
    iexists b, xs
    iframe
    ipureintro; exact hx
  ipureintro
  exact ⟨by simp [sameInput], by simp [sameInput], hx.2.1, hy.2, hx.1, hy.1⟩

variable [package_sem : math.big.Assumptions]

abbrev lehmerGcdFor (P : Int → Prop) (da : DFrac := .own 1) (db : DFrac := .own 1) : Prop :=
  ∀ (source : SliceArg) (p x y l m : Loc) (z0 x0 y0 a0 b0 : Int), a0 ≠ 0 → b0 ≠ 0 →
    (y ≠ null → source = none) → P b0.natAbs →
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ ownInt p z0 ∗ optionalInt x x0 ∗
        optionalInt y y0 ∗ argument source l a0 da ∗ ownInt m b0 db }}
      (App (App (App (App (Val (p @!! go.GoType.PointerType Int'.ty @!! go!"lehmerGCD"))
        (Val #x)) (Val #y)) (Val #l)) (Val #m))
    {{ RET #p; ownInt p (Int.gcd a0 b0) ∗ argument source l a0 da ∗ ownInt m b0 db ∗
        ∃ u v : Int, (if x = null then iprop(True) else
          if a0 < 0 then signedInt x u else ownInt x u) ∗ optionalInt y v ∗
          ⌜a0*u + b0*v = ↑(Int.gcd a0 b0) ∧ -(b0.natAbs : Int) ≤ u ∧ u ≤ ↑b0.natAbs ∧
            (b0.natAbs = 1 → u = 0)⌝ }}

set_option maxHeartbeats 4000000 in
theorem wp_lehmerSharesFor {P : Int → Prop} (da db : DFrac)
    (down : ∀ x y, x ≤ y → P y → P x)
    (mul : ∀ (p q r : Loc) (z x y : Int), P y.natAbs →
      {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ ownInt p z ∗ ownInt q x da ∗ ownInt r y }}
        (App (App (Val (p @!! go.GoType.PointerType Int'.ty @!! go!"Mul")) (Val #q)) (Val #r))
      {{ RET #p; ownInt p (x*y) ∗ ownInt q x da ∗ ownInt r y }})
    (div : ∀ (p r : Loc) (x y : Int), y ≠ 0 → P y.natAbs →
      {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ ownInt p x ∗ ownInt r y db }}
        (App (App (Val (p @!! go.GoType.PointerType Int'.ty @!! go!"Div")) (Val #p)) (Val #r))
      {{ RET #p; ownInt p (x/y) ∗ ownInt r y db }})
    (set : math.big.Int.Set.spec (GF := GF) (hG := hG))
    (absA : Int.Abs.fracSpec (GF := GF) (hG := hG) da)
    (absB : Int.Abs.fracSpec (GF := GF) (hG := hG) db)
    (set64 : math.big.Int.SetInt64.spec (GF := GF) (hG := hG))
    (cmp : nat.cmp.spec (GF := GF) (hG := hG))
    (add : nat.add.spec (GF := GF) (hG := hG))
    (sub : nat.sub.spec (GF := GF) (hG := hG))
    (mulW_spec : mulW.spec (GF := GF) (hG := hG))
    (sim : lehmerSimulate.spec (GF := GF) (hG := hG))
    (update : lehmerUpdate.spec (GF := GF) (hG := hG))
    (step : euclideanStepFor (GF := GF) (hG := hG) P)
    (copyNat : nat.set.spec (GF := GF) (hG := hG)) :
    lehmerGcdFor (GF := GF) (hG := hG) P da db :=
    fun source p x y l m z0 x0 y0 a0 b0 ha0 hb0 fy size => by
  wp_start as ⟨Hp, Hx, Hy, Hl, Hm⟩
  wp_auto
  wp_alloc i as Hi
  ihave Hi := ownInt_zero i $$ Hi
  wp_apply wp_abs_argument da absA copyNat source i l 0 a0 $$ [$Hi $Hl] as ⟨Hi, Hl⟩
  wp_alloc j as Hj
  ihave Hj := ownInt_zero j $$ Hj
  ihave %hj := ownInt_ne_frac j m _ _ _ $$ [$Hj $Hm]
  have cb := absB j m 0 b0
  simp only [hj, ↓reduceIte] at cb
  wp_apply cb $$ [$Hm $Hj] as ⟨Hj, Hm⟩
  let ext := Bool.or (!decide (x = null)) (!decide (y = null))
  wp_bind (If _ _ _)
  iapply (wp_wand (Φ := fun ret => iprop(⌜ret = #ext⌝ ∗ y_ptr ↦ y))) $$ [y]
  · wp_if_destruct <;> iframe <;> ipureintro <;> simp [ext, *]
  iintro %ret ⟨%hr, y⟩
  subst ret
  wp_auto
  wp_bind (If _ _ _)
  iapply (wp_wand (Φ := fun ret => iprop(⌜ret = executeVal⌝ ∗ ∃ u v : Loc,
    Ua_ptr ↦ u ∗ Ub_ptr ↦ v ∗ coefficients ext u v 1 0))) $$ [Ua Ub]
  · cases he : ext
    · wp_auto
      isplitr
      · ipureintro; rfl
      iexists (zero_val Loc), (zero_val Loc)
      iframe
      simp only [coefficients, Bool.false_eq_true, ↓reduceIte]
      ipureintro; trivial
    wp_auto
    wp_alloc h as Hh
    ihave Hh := ownInt_zero h $$ Hh
    wp_apply set64 h 0 (W64 1) $$ Hh as Hh
    ihave Hk := ownInt_zero «$r0_ptr» $$ «$r0»
    isplitr
    · ipureintro; rfl
    iexists h, «$r0_ptr»
    simp only [coefficients, ↓reduceIte]
    iframe
  iintro %ret ⟨%hr, %u, %v, Ua, Ub, Hu⟩
  subst ret
  wp_auto
  rename_i Q
  irename «$r0» => Hr
  irename «$r0» => Hq
  ihave Hq := ownInt_zero Q $$ Hq
  ihave Hr := ownInt_zero «$r0_ptr» $$ Hr
  iunfold ownInt at Hi
  iunfold ownInt at Hj
  icases Hi with ⟨%ia, %xs, Hi, Hxs, Hxc, %hx⟩
  icases Hj with ⟨%jb, %ys, Hj, Hys, Hyc, %hy⟩
  wp_auto
  wp_method_call
  wp_auto
  wp_apply cmp _ _ xs ys _ _ (fun _ => hx.2.1) (fun _ => hy.2.1) $$ [$Hxs $Hys] as ⟨Hxs, Hys⟩
  let a : Int := a0.natAbs
  let b : Int := b0.natAbs
  have ha : 0 < a := by unfold a; omega
  have hb : 0 < b := by unfold b; omega
  have hx' : a = natValue xs := by
    have := natValue_nonneg xs
    have he := hx.1
    unfold a at *
    split at he <;> omega
  have hy' : b = natValue ys := by
    have := natValue_nonneg ys
    have he := hy.1
    unfold b at *
    split at he <;> omega
  ihave Hi : ownInt i a $$ [Hi Hxs Hxc]
  · unfold ownInt
    iexists ia, xs
    iframe
    ipureintro; exact hx
  ihave Hj : ownInt j b $$ [Hj Hys Hyc]
  · unfold ownInt
    iexists jb, ys
    iframe
    ipureintro; exact hy
  rw [← hx', ← hy']
  wp_bind (If _ _ _)
  iapply (wp_wand (Φ := fun ret => iprop(⌜ret = executeVal⌝ ∗
    ∃ (f g h k : Loc) (c d w t : Int), A_ptr ↦ f ∗ B_ptr ↦ g ∗ Ua_ptr ↦ h ∗ Ub_ptr ↦ k ∗
      ownInt f c ∗ ownInt g d ∗ coefficients ext h k w t ∗ ⌜GcdState a b c d w t⌝)))
    $$ [A B Ua Ub Hi Hj Hu]
  · by_cases lt : a < b
    · rw [Int.sign_eq_neg_one_of_neg (by omega)]
      wp_auto
      isplitr
      · ipureintro; rfl
      iexists j, i, v, u, b, a, 0, 1
      iframe B A Ua Ub Hi Hj
      isplitl
      · cases ext <;> simp only [coefficients, Bool.false_eq_true, ↓reduceIte]
        · ipureintro; trivial
        icases Hu with ⟨Hu, Hv⟩
        iframe
      ipureintro; exact GcdState.swapped ha hb (by omega)
    have hs : ¬sint.Z (W64 (a-b).sign) < sint.Z (W64 0) := by
      by_cases eq : a = b
      · rw [eq, Int.sub_self]; decide
      rw [Int.sign_eq_one_of_pos (by omega)]; decide
    rw [decide_eq_false hs]
    wp_auto
    isplitr
    · ipureintro; rfl
    iexists i, j, u, v, a, b, 1, 0
    iframe
    ipureintro; exact GcdState.start ha hb (by omega)
  iintro %ret ⟨%hr, %f, %g, %h, %k, %c, %d, %w, %t, A, B, Ua, Ub, Hf, Hg, Hu, %hs⟩
  subst ret
  wp_auto
  ihave Hq := signed_of_own _ _ $$ Hq
  ihave Hr := signed_of_own _ _ $$ Hr
  wp_bind (App (App (App (Val doFor) _) _) _)
  iapply (wp_wand (Φ := fun ret => iprop(⌜ret = executeVal⌝ ∗ extended_ptr ↦ ext ∗ q_ptr ↦ Q ∗
    ∃ (f g h k R : Loc) (c d w t S T : Int), A_ptr ↦ f ∗ B_ptr ↦ g ∗ Ua_ptr ↦ h ∗ Ub_ptr ↦ k ∗
      r_ptr ↦ R ∗ ownInt f c ∗ ownInt g d ∗ coefficients ext h k w t ∗ signedInt Q S ∗
      signedInt R T ∗ ⌜GcdState a b c d w t ∧ d < 2^64⌝)))
    $$ [extended q r A B Ua Ub Hq Hr Hf Hg Hu]
  · ihave HI : (∃ (f g h k R : Loc) (c d w t S T : Int),
        "A" ∷ A_ptr ↦ f ∗ "B" ∷ B_ptr ↦ g ∗ "Ua" ∷ Ua_ptr ↦ h ∗ "Ub" ∷ Ub_ptr ↦ k ∗
        "extended" ∷ extended_ptr ↦ ext ∗ "q" ∷ q_ptr ↦ Q ∗ "r" ∷ r_ptr ↦ R ∗
        "Hf" ∷ ownInt f c ∗ "Hg" ∷ ownInt g d ∗ "Hu" ∷ coefficients ext h k w t ∗
        "Hq" ∷ signedInt Q S ∗ "Hr" ∷ signedInt R T ∗ "%st" ∷ ⌜GcdState a b c d w t⌝ : IProp GF)
        $$ [extended q r A B Ua Ub Hq Hr Hf Hg Hu]
    · iexists f, g, h, k, «$r0_ptr», c, d, w, t, 0, 0
      iframe
      ipureintro; exact hs
    wp_for HI
    iunfold ownInt at Hg
    icases Hg with ⟨%e, %ws, Hg, Hw, Hwc, %he⟩
    ihave %hw := ownSlice_len $$ Hw
    wp_auto
    have hd : d = natValue ws := by
      have := natValue_nonneg ws
      have := st.nonneg
      have hv := he.1
      split at hv <;> omega
    have small := natValue_lt_word ws he.2.1
    ihave Hg : ownInt g d $$ [Hg Hw Hwc]
    · unfold ownInt
      iexists e, ws
      iframe
      ipureintro; exact he
    rw [if_decide_bool_eq_true]
    by_cases big : sint.Z (W64 1) < sint.Z e.abs'.len
    · rw [decide_eq_true big, ite_eq_left rfl]
      have hd' : 2^64 ≤ d := by
        have hl : 1 < ws.length := by word
        omega
      wp_auto
      wp_apply sim f g c d st.ordered hd' $$ [$Hf $Hg] as
        %u0 %u1 %v0 %v1 %even ⟨Hf, Hg, %red⟩
      wp_if_destruct
      · wp_apply step f g h k Q R ext c d w t S T (by omega)
          (down _ _ (st.divisor_bounds (Int.le_of_lt hb)).1 size)
          (down _ _ (st.divisor_bounds (Int.le_of_lt hb)).2 size) $$ [$Hf $Hg $Hu $Hq $Hr] as
          %h' %k' ⟨Hf, Hg, Hu, %s', Hq, Hr⟩
        wp_for_post
        iexists g, R, h', k', f, d, c.tmod d, t, w - c.tdiv d*t, s', c
        iframe
        ipureintro; exact st.euclidean (by omega)
      have st' := st.simulate (by omega) (red Hif)
      wp_apply update f g Q R c d S T u0 u1 v0 v1 even $$ [$Hf $Hg $Hq $Hr] as ⟨Hf, Hg, Hq, Hr⟩
      cases ext
      · wp_auto
        wp_for_post
        iexists f, g, h, k, R, _, _, _, _, _, _
        iframe A B Ua Ub extended q r Hf Hg Hq Hr
        isplitl
        · simp only [coefficients, Bool.false_eq_true, ↓reduceIte]
          ipureintro; trivial
        ipureintro; exact st'
      simp only [coefficients, ↓reduceIte]
      icases Hu with ⟨Hu, Hv⟩
      wp_auto
      wp_apply update h k Q R w t _ _ u0 u1 v0 v1 even $$ [$Hu $Hv $Hq $Hr] as ⟨Hu, Hv, Hq, Hr⟩
      wp_for_post
      iexists f, g, h, k, R, _, _, _, _, _, _
      iframe A B Ua Ub extended q r Hf Hg Hq Hr
      isplitl
      · isplitl [Hu] <;> iframe
      ipureintro; exact st'
    rw [decide_eq_false big, ite_eq_right (by decide)]
    rw [ite_eq_left (decide_eq_true rfl)]
    iframe extended q
    iexists f, g, h, k, R, c, d, w, t, S, T
    iframe
    ipureintro; exact ⟨st, by rw [hd]; exact small.mpr (by word)⟩
  iintro %ret ⟨%hr, extended, q, %F, %G, %U, %V, %R, %C, %D, %W, %T, %s, %t',
    A, B, Ua, Ub, r, Hf, Hg, Hu, Hq, Hr, %st, %small⟩
  subst ret
  wp_auto

  wp_bind (If _ _ _)
  iapply (wp_wand (Φ := fun ret => iprop(⌜ret = executeVal⌝ ∗ ∃ (f h j : Loc) (c w t : Int),
      B_ptr ↦ j ∗ A_ptr ↦ f ∗ Ua_ptr ↦ h ∗ ownInt f c ∗ (if ext then ownInt h w else iprop(True)) ∗
      ⌜GcdState a b c 0 w t⌝))) $$ [extended q r A B Ua Ub Hq Hr Hf Hg Hu]
  · icases magnitude_header G D st.nonneg $$ Hg with ⟨%e, Hg, Hret, %hz, -⟩
    wp_auto
    ihave Hg := Hret $$ Hg
    wp_if_destruct
    · have hd := hz.mp Hif
      wp_bind (If _ _ _)
      iapply (wp_wand (Φ := fun ret => iprop(⌜ret = executeVal⌝ ∗ extended_ptr ↦ ext ∗
        ∃ (f g h k : Loc) (c d w t : Int), A_ptr ↦ f ∗ B_ptr ↦ g ∗ Ua_ptr ↦ h ∗ Ub_ptr ↦ k ∗
          ownInt f c ∗ ownInt g d ∗ coefficients ext h k w t ∗
          ⌜GcdState a b c d w t ∧ c < 2^64 ∧ d < 2^64⌝)))
        $$ [extended q r A B Ua Ub Hq Hr Hf Hg Hu]
      · icases magnitude_header F C (Int.le_of_lt st.positive) $$ Hf with ⟨%e', Hf, Hret, -, %hi'⟩
        wp_auto
        ihave Hf := Hret $$ Hf
        wp_if_destruct
        · wp_apply step F G U V Q R ext C D W T s t' (by omega)
            (down _ _ (st.divisor_bounds (Int.le_of_lt hb)).1 size)
            (down _ _ (st.divisor_bounds (Int.le_of_lt hb)).2 size) $$ [$Hf $Hg $Hu $Hq $Hr] as
            %h' %k' ⟨Hf, Hg, Hu, -⟩
          iframe extended
          isplitr
          · ipureintro; rfl
          iexists G, R, h', k', D, C.tmod D, T, W - C.tdiv D*T
          iframe
          ipureintro; exact ⟨st.euclidean hd, small, Int.lt_trans (Int.tmod_lt_of_pos C hd) small⟩
        iframe extended
        iexists F, G, U, V, C, D, W, T
        iframe
        ipureintro; exact ⟨st, by omega, small⟩
      iintro %ret ⟨%hr, extended, %f', %g', %h', %k', %c', %d', %w', %t'',
        A, B, Ua, Ub, Hf, Hg, Hu, %st', %hc', %hd'⟩
      subst ret
      wp_auto
      icases magnitude_header g' d' st'.nonneg $$ Hg with ⟨%e', Hg, Hret, %hz', -⟩
      wp_auto
      ihave Hg := Hret $$ Hg
      wp_if_destruct
      · icases single_word f' c' st'.positive hc' $$ Hf with ⟨%af, %aw, Hf, Haw, Hret, %ea⟩
        icases single_word g' d' (hz'.mp Hif) hd' $$ Hg with ⟨%bg, %bw, Hg, Hbw, -, %eb⟩
        subst c' d'
        wp_auto
        ihave %la := ownSlice_len $$ Haw
        ihave %lb := ownSlice_len $$ Hbw
        simp only [List.length_cons, List.length_nil] at la lb
        rw [ite_eq_left (by word)]
        wp_apply wp_load_slice_index af.abs' (sint.Z (W64 0)) [aw] _ aw (by decide) $$ [Haw] as Haw
        · iframe; ipureintro; rfl
        try wp_auto
        rw [ite_eq_left (by word)]
        wp_apply wp_load_slice_index bg.abs' (sint.Z (W64 0)) [bw] _ bw (by decide) $$ [Hbw] as Hbw
        · iframe; ipureintro; rfl

        wp_auto
        wp_bind (If _ _ _)
        iapply (wp_wand (Φ := fun ret => iprop(⌜ret = executeVal⌝ ∗
          ∃ (c : w64) (u v : Int), aWord_ptr ↦ c ∗ Ua_ptr ↦ h' ∗
            (if ext then ownInt h' u else iprop(True)) ∗ ⌜GcdState a b (uint.Z c) 0 u v⌝)))
          $$ [aWord bWord Ua Ub Hu]
        · cases ext
          · wp_auto
            ihave HI : (∃ (c d : w64) (u v : Int), "aWord" ∷ aWord_ptr ↦ c ∗ "bWord" ∷ bWord_ptr ↦ d ∗
                "%state" ∷ ⌜GcdState a b (uint.Z c) (uint.Z d) u v⌝ : IProp GF) $$ [aWord bWord]
            · iexists aw, bw, w', t''
              iframe
              ipureintro; exact st'
            wp_for HI
            by_cases hz : d = W64 0
            · subst d
              rw [decide_eq_true (show W64 0 = W64 0 from rfl), Bool.not_true, ite_eq_right (by simp [false_neq_true]), ite_eq_left (decide_eq_true rfl)]
              isplitr
              · ipureintro; trivial
              iexists c, u, v
              iframe
              isplitr
              · ipureintro; trivial
              ipureintro; exact state
            rw [decide_eq_false hz, Bool.not_false, ite_eq_left (decide_eq_true rfl)]
            wp_auto
            rw [ite_eq_right (show uint.Z d ≠ 0 by word)]
            wp_auto
            wp_for_post
            iframe Ua Hu
            iexists d, c%d, v, u - uint.Z (c/d)*v
            iframe
            ipureintro; exact state.word (by word)
          simp only [coefficients, ↓reduceIte]
          icases Hu with ⟨Hu, Hv⟩
          wp_auto
          ihave HI : (∃ (c d p q r t : w64) (par : Bool),
              "aWord" ∷ aWord_ptr ↦ c ∗ "bWord" ∷ bWord_ptr ↦ d ∗
              "ua" ∷ ua_ptr ↦ p ∗ "ub" ∷ ub_ptr ↦ q ∗ "va" ∷ va_ptr ↦ r ∗ "vb" ∷ vb_ptr ↦ t ∗
              "even" ∷ even_ptr ↦ par ∗ "%state" ∷ ⌜WordGcd a b w' t'' aw bw c d p q r t par⌝ :
              IProp GF) $$ [aWord bWord ua ub va vb even]
          · iexists aw, bw, (W64 1), (W64 0), (W64 0), (W64 1), true
            iframe
            ipureintro; exact WordGcd.start st'
          wp_for HI
          by_cases hz : d = W64 0
          · subst d
            rw [decide_eq_true (show W64 0 = W64 0 from rfl), Bool.not_true, ite_eq_right (by simp [false_neq_true]), ite_eq_left (decide_eq_true rfl)]
            wp_auto
            ihave Hu := signed_of_own _ _ $$ Hu
            ihave Hv := signed_of_own _ _ $$ Hv
            have mu := mulW_spec h' h' w' w' (!par) p
            have mv := mulW_spec k' k' t'' t'' par r
            simp only [↓reduceIte] at mu mv
            wp_apply mu $$ [$Hu] as ⟨Hu, -⟩
            wp_apply mv $$ [$Hv] as ⟨Hv, -⟩
            ihave H := arithmetic_signed h' k' _ _ $$ [$Hu $Hv]
            wp_apply wp_add_framed cmp add sub h' h' k' _ _ _ $$ [$H] as ⟨Hu, -⟩
            isplitr
            · ipureintro; rfl
            iexists c, _, _
            iframe
            ipureintro; exact state.gcd
          rw [decide_eq_false hz, Bool.not_false, ite_eq_left (decide_eq_true rfl)]
          wp_auto
          simp only [show uint.Z d ≠ 0 by word, ↓reduceIte]
          wp_auto
          rw [ite_eq_right (show uint.Z d ≠ 0 by word)]
          wp_auto
          wp_for_post
          iframe Ua Ub Hu Hv
          iexists d, c%d, q, p + c/d*q, t, r + c/d*t, (!par)
          iframe
          ipureintro; exact state.step (by word)

        iintro %ret ⟨%hr, %res, %u', %v', aWord, Ua, Hu, %hs'⟩
        subst ret
        wp_auto
        rw [ite_eq_left (show 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z af.abs'.len by word)]
        wp_apply wp_store_slice_index af.abs' (sint.Z (W64 0)) [aw] res $$ [Haw] as Haw

        · iframe; ipureintro; simp only [List.length_cons, List.length_nil]; word
        ihave Hpos : ⌜0 < uint.Z res⌝ $$ []
        · ipureintro; exact hs'.positive
        ihave Hf : ownInt f' (uint.Z res) $$ [Hf Haw Hret Hpos]
        · iapply Hret $$ Hpos Hf Haw
        isplitr
        · ipureintro; rfl
        iexists f', h', g', uint.Z res, u', v'
        iframe
        ipureintro; exact hs'
      have eq : d' = 0 := by have := st'.nonneg; omega
      subst d'
      isplitr
      · ipureintro; trivial
      iexists f', h', g', c', w', t''
      iframe B A Ua Hf
      isplitl
      · cases ext <;> simp only [coefficients, Bool.false_eq_true, ↓reduceIte]
        · ipureintro; trivial
        icases Hu with ⟨Hu, -⟩
        iframe
      ipureintro; exact st'
    have eq : D = 0 := by have := st.nonneg; omega
    subst D
    isplitr
    · ipureintro; trivial
    iexists F, U, G, C, W, T
    iframe B A Ua Hf
    isplitl
    · cases ext <;> simp only [coefficients, Bool.false_eq_true, ↓reduceIte]
      · ipureintro; trivial
      icases Hu with ⟨Hu, -⟩
      iframe
    ipureintro; exact st
  iintro %ret ⟨%hr, %out, %coef, %bp, %gcd, %val, %other, B, A, Ua, Hout, Hcoef, %state⟩
  subst ret
  icases argument.read source l a0 da $$ Hl with ⟨%header, Hl, Hret, %hn⟩
  icases readIntHeader _ _ _ $$ Hl with ⟨Hln, Hla, Hlc⟩
  wp_auto
  ihave Hl := Hlc $$ Hln Hla
  ihave Hl := Hret $$ Hl



  let uval := if a0 < 0 then -val else val
  have he : a0 * uval = a * val := by
    unfold uval a
    split <;> simp [show (a0.natAbs : Int) = if a0 < 0 then -a0 else a0 by split <;> omega, *, Int.mul_neg, Int.neg_mul]
  obtain ⟨heg, dvd, lo, hi⟩ := state.finish
  have eg : gcd = ↑(Int.gcd a0 b0) := by simpa [a, b, Int.gcd] using heg
  have dvd' : b0 ∣ gcd - a0*uval := by
    rw [he]
    apply Int.dvd_trans _ dvd
    unfold b
    by_cases h : b0 < 0
    · rw [show (b0.natAbs : Int) = -b0 by omega]; simp
    rw [show (b0.natAbs : Int) = b0 by omega]
    exact Int.dvd_refl _
  wp_bind (If _ _ _)
  iapply (wp_wand (Φ := fun ret => iprop(⌜ret = executeVal⌝ ∗ argument source l a0 da ∗ ownInt m b0 db ∗
      optionalInt y ((gcd-a0*uval)/b0) ∗ A_ptr ↦ out ∗ Ua_ptr ↦ coef ∗ negA_ptr ↦ header.neg' ∗
      ownInt out gcd ∗ (if ext then ownInt coef val else iprop(True)))))
      $$ [y a b B A Ua negA Hout Hcoef Hl Hm Hy]
  · wp_if_destruct
    · simp only [optionalInt, ↓reduceIte]
      iframe
    have hext : ext = true := by simp [ext, Hif]
    simp only [hext, optionalInt, Hif, ↓reduceIte]
    simp only [fy Hif, argument]
    ihave %ym := ownInt_ne_frac y m _ _ _ $$ [$Hy $Hm]
    rw [decide_eq_false ym]
    wp_auto
    wp_apply mul y l coef y0 a0 val (down _ b (by omega) size)
      $$ [$Hy $Hl $Hcoef] as ⟨Hy, Hl, Hcoef⟩
    wp_bind (If _ _ _)
    iapply (wp_wand (Φ := fun ret => iprop(⌜ret = executeVal⌝ ∗ y_ptr ↦ y ∗ signedInt y (a0*uval))))
      $$ [y Hy]
    · rw [hn]
      wp_if_destruct
      · iunfold ownInt at Hy
        icases Hy with ⟨%e, %ws, Hy, Hw, Hc, %hy'⟩
        wp_auto
        iframe y
        unfold signedInt
        isplitr
        · ipureintro; rfl
        iexists _, ws
        iframe
        ipureintro
        refine ⟨?_, hy'.2.1⟩
        simp only [uval, Hif, ↓reduceIte, Int.mul_neg, hy'.1]
        cases e.neg' <;> simp
      ihave Hy := signed_of_own _ _ $$ Hy
      simp only [uval, Hif, ↓reduceIte]
      iframe
    iintro %ret ⟨%hr, y, Hy⟩
    subst ret
    wp_auto
    ihave H := arithmetic_signed_right y out gcd _ $$ [$Hout $Hy]
    wp_apply wp_sub_framed cmp add sub y out y _ _ _ $$ [$H] as ⟨Hy, Hout⟩
    wp_apply div y m _ _ hb0 size $$ [$Hy $Hm] as ⟨Hy, Hm⟩
    iframe
    ipureintro; rfl
  iintro %ret ⟨%hr, Hl, Hm, Hy, A, Ua, negA, Hout, Hcoef⟩
  subst ret
  wp_auto
  wp_bind (If _ _ _)
  iapply (wp_wand (Φ := fun ret => iprop(⌜ret = executeVal⌝ ∗ (if x = null then iprop(True)
    else if a0 < 0 then signedInt x uval else ownInt x uval)))) $$ [x Ua negA Hx Hcoef]
  · wp_if_destruct
    · isplitr <;> ipureintro <;> trivial
    have hext : ext = true := by simp [ext, Hif]
    simp only [hext, optionalInt, Hif, ↓reduceIte]
    ihave %xc := ownInt_ne x coef _ _ $$ [$Hx $Hcoef]
    have call := set x coef x0 val
    simp only [xc, ↓reduceIte] at call
    wp_apply call $$ [$Hcoef $Hx] as ⟨Hx, -⟩
    rw [hn]
    wp_if_destruct
    · iunfold ownInt at Hx
      icases Hx with ⟨%e, %ws, Hx, Hw, Hc, %hx''⟩
      wp_auto
      isplitr
      · ipureintro; rfl
      simp only [uval, Hif, ↓reduceIte, signedInt]
      iexists _, ws
      iframe
      ipureintro
      refine ⟨?_, hx''.2.1⟩
      cases he : e.neg' <;> simp [hx''.1, he]
    simp only [uval, Hif, ↓reduceIte]
    iframe
  iintro %ret ⟨%hr, Hx⟩
  subst ret
  wp_auto
  ihave %po := ownInt_ne p out _ _ $$ [$Hp $Hout]
  have call := set p out z0 gcd
  simp only [po, ↓reduceIte] at call
  wp_apply call $$ [$Hout $Hp] as ⟨Hp, -⟩
  iapply HΦ
  rw [← eg]
  iframe Hp Hl Hm
  iexists uval, (gcd - a0*uval)/b0
  iframe
  ipureintro
  have hdiv := Int.mul_ediv_cancel' dvd'
  constructor
  · rw [hdiv]; omega
  have unit := state.unit
  unfold b at unit
  unfold uval
  unfold b at lo hi
  split <;> omega

theorem wp_lehmerGCDFor {P : Int → Prop}
    (down : ∀ x y, x ≤ y → P y → P x)
    (mul : rightProduct (GF := GF) (hG := hG) P)
    (qr : signedQuoRemFor (GF := GF) (hG := hG) P)
    (set : math.big.Int.Set.spec (GF := GF) (hG := hG))
    (abs : math.big.Int.Abs.spec (GF := GF) (hG := hG))
    (set64 : math.big.Int.SetInt64.spec (GF := GF) (hG := hG))
    (cmp : nat.cmp.spec (GF := GF) (hG := hG))
    (add : nat.add.spec (GF := GF) (hG := hG))
    (sub : nat.sub.spec (GF := GF) (hG := hG))
    (mulW_spec : mulW.spec (GF := GF) (hG := hG))
    (sim : lehmerSimulate.spec (GF := GF) (hG := hG))
    (update : lehmerUpdate.spec (GF := GF) (hG := hG))
    (step : euclideanStepFor (GF := GF) (hG := hG) P)
    (copyNat : nat.set.spec (GF := GF) (hG := hG)) :
    lehmerGcdFor (GF := GF) (hG := hG) P := by
  apply wp_lehmerSharesFor (.own 1) (.own 1) down _ _ set _ _ set64 cmp add sub mulW_spec sim update step copyNat
  · intro p q r z x y size
    iintro %Φ ⟨#Hpkg, Hp, Hq, Hr⟩ HΦ
    ihave %pq := ownInt_ne p q _ _ $$ [$Hp $Hq]
    ihave %pr := ownInt_ne p r _ _ $$ [$Hp $Hr]
    ihave %ne := ownInt_ne q r _ _ $$ [$Hq $Hr]
    have call := mul p q r x y ne size
    simp [binaryInputs, keptInputs, pq, pr, ne] at call
    wp_apply call $$ [Hp Hq Hr] as H
    · iframe Hq Hr; iexists z; iframe
    iapply HΦ; iexact H
  · intro p r x y h size
    iintro %Φ ⟨#Hpkg, Hp, Hr⟩ HΦ
    icases adjust_inputs p r _ _ $$ [$Hp $Hr] with ⟨H, Hret⟩
    wp_apply wp_euclideanDivFor qr cmp add sub p p r _ _ h size $$ [$H] as ⟨Hp, Hk⟩
    ihave Hr := Hret $$ Hk
    iapply HΦ; iframe
  all_goals simpa [Int.Abs.fracSpec, Int.Abs.spec] using abs

theorem wp_lehmerGCD
    (mul : signedMul (GF := GF) (hG := hG))
    (qr : signedQuoRem (GF := GF) (hG := hG))
    (set : math.big.Int.Set.spec (GF := GF) (hG := hG))
    (abs : math.big.Int.Abs.spec (GF := GF) (hG := hG))
    (set64 : math.big.Int.SetInt64.spec (GF := GF) (hG := hG))
    (cmp : nat.cmp.spec (GF := GF) (hG := hG))
    (add : nat.add.spec (GF := GF) (hG := hG))
    (sub : nat.sub.spec (GF := GF) (hG := hG))
    (mulW_spec : mulW.spec (GF := GF) (hG := hG))
    (sim : lehmerSimulate.spec (GF := GF) (hG := hG))
    (update : lehmerUpdate.spec (GF := GF) (hG := hG))
    (step : euclideanStep (GF := GF) (hG := hG))
    (copyNat : nat.set.spec (GF := GF) (hG := hG)) (source : SliceArg)
    (p x y l m : Loc) (z0 x0 y0 a0 b0 : Int) (ha0 : a0 ≠ 0) (hb0 : b0 ≠ 0)
    (fy : y ≠ null → source = none) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ ownInt p z0 ∗ optionalInt x x0 ∗
        optionalInt y y0 ∗ argument source l a0 ∗ ownInt m b0 }}
      (App (App (App (App (Val (p @!! go.GoType.PointerType Int'.ty @!! go!"lehmerGCD"))
        (Val #x)) (Val #y)) (Val #l)) (Val #m))
    {{ RET #p; ownInt p (Int.gcd a0 b0) ∗ argument source l a0 ∗ ownInt m b0 ∗
        ∃ u v : Int, (if x = null then iprop(True) else
          if a0 < 0 then signedInt x u else ownInt x u) ∗ optionalInt y v ∗
          ⌜a0*u + b0*v = ↑(Int.gcd a0 b0) ∧ -(b0.natAbs : Int) ≤ u ∧ u ≤ ↑b0.natAbs ∧
            (b0.natAbs = 1 → u = 0)⌝ }} :=
  wp_lehmerGCDFor (P := fun _ => True) (fun _ _ _ _ => trivial)
    (rightProduct.unrestricted mul) (signedQuoRem.unrestricted qr) set abs set64 cmp add sub
    mulW_spec sim update step copyNat source p x y l m z0 x0 y0 a0 b0 ha0 hb0 fy trivial

end Perennial.math.big
