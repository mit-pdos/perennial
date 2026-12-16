/- Squaring in caller-provided storage, including the two schoolbook paths. -/
module

public import Perennial.Proof.math.big.FixedProduct
public import Perennial.Spec.math.big.basicSqr
public import Perennial.Spec.math.big.mulWW

@[expose] public section

noncomputable section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

structure SquareFrame (s : GoSlice) (F : IProp GF) (z x : GoSlice)
    (xs : List w64) (dx : DFrac) : Prop where
  borrow : ∀ zs : List w64, covers s (iprop(F ∗ z ↦* zs ∗ x ↦*{dx} xs))
  fresh : ∀ (t : GoSlice) (ts zs : List w64), t.cap = t.len →
    (t ↦* ts ∗ F ∗ z ↦* zs ∗ x ↦*{dx} xs : IProp GF) ⊢
      ⌜apart (GF := GF) (hG := hG) t z⌝

abbrev equalSquare (N : Nat) : Prop :=
  ∀ (p : Loc) (b : GoSlice) (F : IProp GF) (z x : GoSlice)
    (zs xs : List w64) (dx : DFrac),
    zs.length = 2 * xs.length → xs.length ≤ N → 80 ≤ xs.length →
    apart (GF := GF) (hG := hG) z x → SquareFrame b F z x xs dx →
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ stackAfter p b ∗
       F ∗ z ↦* zs ∗ x ↦*{dx} xs }}
      (App (App (App (Val (@! karatsubaSqr)) (Val #p)) (Val #z)) (Val #x))
    {{ RET #(); ∃ rs : List w64, stackAfter p b ∗ F ∗ z ↦* rs ∗ x ↦*{dx} xs ∗
        ⌜natValue rs = natValue xs * natValue xs⌝ }}

abbrev fixedSquare (N : Nat) : Prop :=
  ∀ (p : Loc) (b : GoSlice) (F : IProp GF) (s z x : GoSlice)
    (zs xs : List w64) (dx : DFrac),
    z = slice.slice s w64 (W64 0) z.len →
    apart (GF := GF) (hG := hG) s x →
    zs.length = 2 * xs.length → xs.length ≤ N → SquareFrame b F z x xs dx →
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ stackAfter p b ∗
       F ∗ z ↦* zs ∗ x ↦*{dx} xs }}
      (App (App (Val (s @!! nat.ty @!! go!"sqr")) (Val #p)) (Val #x))
    {{ (r : GoSlice), RET #r; ∃ rs : List w64, stackAfter p b ∗ F ∗ z ↦* rs ∗ x ↦*{dx} xs ∗
        ⌜FixedResult (GF := GF) (hG := hG) z r zs rs (natValue xs * natValue xs)⌝ }}

variable [package_sem : math.big.Assumptions]

omit package_sem in
theorem wp_basicSqr_after (wp_basicSqr : basicSqr.spec (GF := GF) (hG := hG))
    (p : Loc) (s : GoSlice) (F : IProp GF) (z x : GoSlice) (zs xs : List w64) (dq : DFrac)
    (hl : sint.Z z.len = 2 * sint.Z x.len) (hp : 0 < xs.length)
    (hc : covers s (iprop(F ∗ z ↦* zs ∗ x ↦*{dq} xs))) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ stackAfter p s ∗ F ∗ z ↦* zs ∗ x ↦*{dq} xs }}
      (App (App (App (Val (@! basicSqr)) (Val #p)) (Val #z)) (Val #x))
    {{ RET #(); ∃ rs : List w64, stackAfter p s ∗ F ∗ z ↦* rs ∗ x ↦*{dq} xs ∗
        ⌜natValue rs = natValue xs * natValue xs⌝ }} := by
  iintro %Φ ⟨#Hpkg, Hp, HF, Hz, Hx⟩ HΦ
  iunfold stackAfter at Hp
  icases Hp with (Hp | Hp)
  · wp_apply wp_basicSqr p s F z x zs xs dq hl hp hc $$ [$Hp $HF $Hz $Hx] as H
    iapply HΦ; iexact H
  iunfold ownStack at Hp
  icases Hp with ⟨%b, %ws, Hp, Hws, Hcap, %he⟩
  let G := iprop(b.w' ↦* ws ∗ F)
  have hc' : covers b.w' (iprop(G ∗ z ↦* zs ∗ x ↦*{dq} xs)) := by
    unfold covers G
    iintro ⟨⟨Hb, HF⟩, Hz, Hx⟩
    iexists ws; iframe Hb
    iintro Hb; iframe
  ihave HG : G $$ [Hws HF]
  · unfold G; iframe
  ihave Htop : (stackTop p b.w' : IProp GF) $$ [Hp Hcap]
  · unfold stackTop; iframe
  wp_apply wp_basicSqr p b.w' G z x zs xs dq hl hp hc'
    $$ [$Htop $HG $Hz $Hx] as ⟨%rs, Hp, ⟨Hws, HF⟩, Hz, Hx, %hr⟩
  iapply HΦ
  iexists rs
  iframe
  isplitl
  · unfold stackAfter
    iright
    iunfold stackTop at Hp
    icases Hp with (⟨Hp, Hcap⟩ | Hp)
    · unfold ownStack
      iexists b, ws
      iframe
      ipureintro; exact he
    rw [he]; iexact Hp
  ipureintro; exact hr

set_option maxHeartbeats 2000000 in
theorem wp_square_fixed {N : Nat} (kar : equalSquare (GF := GF) (hG := hG) N)
    (wp_alias : math.big.alias.spec (GF := GF) (hG := hG))
    (wp_make : nat.make.spec (GF := GF) (hG := hG))
    (wp_norm : nat.norm.spec (GF := GF) (hG := hG))
    (wp_mulWW : mulWW.spec (GF := GF) (hG := hG))
    (wp_basicMul : basicMul.spec (GF := GF) (hG := hG))
    (wp_basicSqr : basicSqr.spec (GF := GF) (hG := hG)) :
    fixedSquare (GF := GF) (hG := hG) N := fun p b F s z x zs xs dx hs hx hl hn frame => by
  wp_start as ⟨Hp, HF, Hz, Hx⟩
  ihave %lx := ownSlice_len $$ Hx
  ihave %lz := ownSlice_len $$ Hz
  ihave %wz := ownSlice_wf $$ Hz
  have hc : z.cap = s.cap := by rw [hs, (slice_prefix_len _ _).2]
  rw [hc] at wz
  wp_auto
  wp_apply wp_with_defer as %defer Hdefer
  by_cases zero : x.len = W64 0
  · rw [decide_eq_true zero]
    wp_auto
    rw [ite_eq_left (by word)]
    wp_auto
    iapply HΦ
    iexists zs
    iframe
    ipureintro
    have he : xs = [] := List.eq_nil_of_length_eq_zero (by word)
    rw [he, natValue, Int.zero_mul]
    exact FixedResult.empty _ _ _ hs wz.1
  rw [decide_eq_false zero]
  wp_auto
  by_cases one : x.len = W64 1
  · rw [decide_eq_true one]
    wp_auto
    rw [ite_eq_left (by word)]
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp (show xs.length = 1 by word)
    wp_apply wp_load_slice_index x (sint.Z (W64 0)) [a] dx a (by decide) $$ [Hx] as Hx
    · iframe; ipureintro; rfl
    wp_method_call
    wp_auto
    have he : W64 2 = z.len := by simp only [List.length_singleton] at hl; word
    rw [he]
    wp_apply wp_make s z.len wz.1 (.inl wz.2) as %a' Ha
    rw [ite_eq_left wz.2]
    icases Ha with %ha
    rw [← hs] at ha
    subst a'
    rw [ite_eq_left (by word)]
    wp_auto
    rw [ite_eq_left (by word)]
    wp_auto
    wp_apply wp_mulWW a a as %hi %lo %hprod
    wp_apply wp_store_slice_index z (sint.Z (W64 1)) zs hi $$ [Hz] as Hz
    · iframe; ipureintro; word
    wp_apply wp_store_slice_index z (sint.Z (W64 0)) _ lo $$ [Hz] as Hz
    · iframe; ipureintro; rw [List.length_set]; word
    wp_method_call
    wp_auto
    wp_apply wp_norm z _ _ $$ Hz as %r ⟨Hz, %hr⟩
    iapply HΦ
    iexists _
    iframe
    ipureintro
    have hv : natValue ((zs.set 1 hi).set 0 lo) = natValue [a] * natValue [a] := by
      have h2 : zs.length = 2 := by word
      match zs with
      | [_, _] => simpa [natValue] using hprod
      | [] | [_] | _::_::_::_ => simp at h2
    exact ⟨hr.1, ⟨hr.2.1, hr.2.2.1⟩, hr.2.2.2.1, hr.2.2.2.2.trans hv, fun _ => hv⟩
  rw [decide_eq_false one]
  wp_auto
  wp_apply wp_alias s x
  rw [decide_eq_false hx]
  wp_auto
  wp_method_call
  wp_auto
  have he : W64 2 * x.len = z.len := by word
  rw [he]
  wp_apply wp_make s z.len wz.1 (.inl wz.2) as %a Ha
  rw [ite_eq_left wz.2]
  icases Ha with %ha
  rw [← hs] at ha
  subst a
  icases big_of_init $$ Hpkg with ⟨-, -, #Hbasic, -, #Hkar, -⟩
  wp_auto
  by_cases h12 : sint.Z x.len < sint.Z (W64 12)
  · rw [decide_eq_true h12]
    wp_auto
    rw [decide_eq_true (show sint.Z x.len < sint.Z (W64 80) by word)]
    wp_auto
    obtain ⟨d, e, rfl⟩ : ∃ d e : DFrac, dx = d • e := by
      cases dx with
      | own q => exact ⟨_, _, dfrac_own_half_half q⟩
      | discard => exact ⟨.discard, .discard, rfl⟩
      | ownDiscard q => exact ⟨.own q, .discard, rfl⟩
    icases ((ownSlice_dfractional x xs).dfractional d e).1 $$ Hx with ⟨Hx, Hy⟩
    wp_apply wp_basicMul z x x zs xs xs d e (by word) (by word) $$ [$Hz $Hx $Hy]
      as ⟨%rs, Hz, Hx, Hy, %hv⟩
    ihave Hx := ((ownSlice_dfractional x xs).dfractional d e).2 $$ [$Hx $Hy]
    wp_method_call
    wp_auto
    wp_apply wp_norm z rs _ $$ Hz as %r ⟨Hz, %hr⟩
    iapply HΦ
    iexists rs
    iframe
    ipureintro
    exact ⟨hr.1, ⟨hr.2.1, hr.2.2.1⟩, hr.2.2.2.1, hr.2.2.2.2.trans hv, fun _ => hv⟩
  rw [decide_eq_false h12]
  wp_auto
  ihave %hp : ⌜p ≠ null⌝ $$ [Hp]
  · icases (stackAfter_view p b).1 $$ Hp with ⟨%a, Hp, -⟩
    iapply typedPointsto_not_null $$ Hp
  rw [decide_eq_false hp]
  wp_auto
  wp_if_destruct
  focus
    wp_apply wp_basicSqr_after wp_basicSqr p b F z x zs xs dx (by word) (by word)
      (frame.borrow zs) $$ [$Hp $HF $Hz $Hx] as ⟨%rs, Hp, HF, Hz, Hx, %hv⟩
  rotate_left
  focus
    have ax : apart (GF := GF) (hG := hG) z x := by
      rw [hs]
      simpa only [apart, sliceIndexRef, slice.slice, show sint.Z (W64 0) = 0 from rfl,
        go.arrayIndexRef_0, show s.cap - W64 0 = s.cap by word] using hx
    wp_apply kar p b F z x zs xs dx hl hn (by word) ax frame
      $$ [$Hp $HF $Hz $Hx] as ⟨%rs, Hp, HF, Hz, Hx, %hv⟩
  all_goals
    wp_method_call
    wp_auto
    wp_apply wp_norm z rs _ $$ Hz as %r ⟨Hz, %hr⟩
    iapply HΦ
    iexists rs
    iframe
    ipureintro
    exact ⟨hr.1, ⟨hr.2.1, hr.2.2.1⟩, hr.2.2.2.1, hr.2.2.2.2.trans hv, fun _ => hv⟩


theorem fixedSquare_small
    (wp_alias : math.big.alias.spec (GF := GF) (hG := hG))
    (wp_make : nat.make.spec (GF := GF) (hG := hG))
    (wp_norm : nat.norm.spec (GF := GF) (hG := hG))
    (wp_mulWW : mulWW.spec (GF := GF) (hG := hG))
    (wp_basicMul : basicMul.spec (GF := GF) (hG := hG))
    (wp_basicSqr : basicSqr.spec (GF := GF) (hG := hG)) :
    fixedSquare (GF := GF) (hG := hG) 79 := by
  apply wp_square_fixed _ wp_alias wp_make wp_norm wp_mulWW wp_basicMul wp_basicSqr
  intro p b F z x zs xs dx hl hn h80
  omega

theorem fixedSquare_all
    (step : ∀ N, fixedSquare (GF := GF) (hG := hG) N →
      equalSquare (GF := GF) (hG := hG) (N+1))
    (wp_alias : math.big.alias.spec (GF := GF) (hG := hG))
    (wp_make : nat.make.spec (GF := GF) (hG := hG))
    (wp_norm : nat.norm.spec (GF := GF) (hG := hG))
    (wp_mulWW : mulWW.spec (GF := GF) (hG := hG))
    (wp_basicMul : basicMul.spec (GF := GF) (hG := hG))
    (wp_basicSqr : basicSqr.spec (GF := GF) (hG := hG)) :
    ∀ N, fixedSquare (GF := GF) (hG := hG) N := by
  intro N
  induction N with
  | zero =>
    intro p b F s z x zs xs dx hs hx hl hn
    exact fixedSquare_small wp_alias wp_make wp_norm wp_mulWW wp_basicMul wp_basicSqr
      p b F s z x zs xs dx hs hx hl (by omega)
  | succ N ih =>
    exact wp_square_fixed (step N ih) wp_alias wp_make wp_norm wp_mulWW wp_basicMul wp_basicSqr

end Perennial.math.big
