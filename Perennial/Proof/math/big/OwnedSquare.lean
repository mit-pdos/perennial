/- Squaring an owned magnitude, including in-place calls and nil stacks. -/
module

public import Perennial.Proof.math.big.LendStack
public import Perennial.Proof.math.big.Make
public import Perennial.Proof.math.big.Normalize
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
variable [package_sem : math.big.Assumptions]

omit package_sem in
theorem wp_square_own
    (wp_basicSqr : basicSqr.spec (GF := GF) (hG := hG))
    (p : Loc) (R : IProp GF) (recv : GoSlice) (z x : GoSlice) (zs xs : List w64) (dq : DFrac)
    (loan : lendStack p R fun b F => SquareFrame b
      (iprop(F ∗ backing recv z ∗ ownSliceCap w64 z (DFrac.own 1) ∗ ownSliceCap w64 x dq)) z x xs dq)
    (hl : sint.Z z.len = 2 * sint.Z x.len) (hp : 0 < xs.length)
    (kar : 80 ≤ xs.length → ∀ N, equalSquare (GF := GF) (hG := hG) N) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ R ∗ backing recv z ∗
       z ↦* zs ∗ ownSliceCap w64 z (DFrac.own 1) ∗ x ↦*{dq} xs ∗ ownSliceCap w64 x dq }}
      (App (App (App (Val (@! (if xs.length < 80 then basicSqr else karatsubaSqr)))
        (Val #p)) (Val #z)) (Val #x))
    {{ RET #(); ∃ rs : List w64, R ∗ backing recv z ∗ z ↦* rs ∗ ownSliceCap w64 z (DFrac.own 1) ∗
      x ↦*{dq} xs ∗ ownSliceCap w64 x dq ∗ ⌜natValue rs = natValue xs * natValue xs⌝ }} := by
  iintro %Φ ⟨#Hpkg, Hp, Hb, Hz, Hzc, Hx, Hxc⟩ HΦ
  ihave %ax := apart_owned z x zs xs dq $$ [$Hz $Hzc $Hx $Hxc]
  ihave %lx := ownSlice_len $$ Hx
  ihave %lz := ownSlice_len $$ Hz
  unfold lendStack at loan
  icases loan $$ Hp with ⟨%b, %F, Htop, Hs, %frame, Hclose⟩
  by_cases small : xs.length < 80
  focus
    rw [ite_eq_left small]
    wp_apply wp_basicSqr p b _ z x zs xs dq hl hp (frame.borrow zs)
      $$ [$Htop $Hs $Hb $Hzc $Hxc $Hz $Hx] as ⟨%rs, Hp, ⟨Hs, Hb, Hzc, Hxc⟩, Hz, Hx, %hr⟩
  rotate_left
  focus
    rw [ite_eq_right small]
    ihave Hp : (stackAfter p b : IProp GF) $$ [Htop]
    · unfold stackAfter; ileft; iframe
    wp_apply kar (by omega) xs.length p b _ z x zs xs dq (by word) (by omega) (by omega) ax frame
      $$ [$Hp $Hs $Hb $Hzc $Hxc $Hz $Hx] as ⟨%rs, Hp, ⟨Hs, Hb, Hzc, Hxc⟩, Hz, Hx, %hr⟩
  all_goals
    ihave Hp := Hclose $$ Hp Hs
    iapply HΦ
    iexists rs
    iframe
    ipureintro; exact hr

set_option maxHeartbeats 3000000 in
theorem wp_square_lent
    (wp_alias : math.big.alias.spec (GF := GF) (hG := hG))
    (wp_make : nat.make.spec (GF := GF) (hG := hG))
    (wp_norm : nat.norm.spec (GF := GF) (hG := hG))
    (wp_mulWW : mulWW.spec (GF := GF) (hG := hG))
    (wp_basicMul : basicMul.spec (GF := GF) (hG := hG))
    (wp_basicSqr : basicSqr.spec (GF := GF) (hG := hG))
    (wp_get : getStack.spec (GF := GF) (hG := hG))
    (wp_free : stack.free.spec (GF := GF) (hG := hG)) :
    ∀ (p : Loc) (R : IProp GF) (z x : GoSlice) (zs xs : List w64) (dx : Option DFrac),
    sameInput dx z x zs xs → (p ≠ null → squareLoan p R z x xs dx) →
    (80 ≤ xs.length → ∀ N, equalSquare (GF := GF) (hG := hG) N) →
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ R ∗
        z ↦* zs ∗ ownSliceCap w64 z (DFrac.own 1) ∗ productOperand dx x xs }}
      (App (App (Val (z @!! nat.ty @!! go!"sqr")) (Val #p)) (Val #x))
    {{ (r : GoSlice), RET #r; ∃ rs : List w64, R ∗ backing z r ∗
        r ↦* rs ∗ ownSliceCap w64 r (DFrac.own 1) ∗ productOperand dx x xs ∗
        ⌜natNormalized rs ∧ natValue rs = natValue xs * natValue xs⌝ }} :=
    fun p R z x zs xs dx ax loan kar => by
  have make := wp_make_owned wp_make
  have norm := wp_norm_owned wp_norm
  wp_start as ⟨Hp, Hz, Hzc, Hx⟩
  ihave %lx := productOperand.info z x zs xs dx ax $$ [$Hz $Hx]
  ihave %wz := ownSlice_wf $$ Hz
  unfold maxAddr at lx
  wp_auto
  wp_apply wp_with_defer as %defer Hdefer
  by_cases zero : x.len = W64 0
  · rw [decide_eq_true zero]
    wp_auto
    rw [ite_eq_left (by word)]
    wp_auto
    icases ownSlice_slice_with_cap (W64 0) (W64 0) z zs ⟨by decide, by decide, wz.1⟩
      $$ [$Hz $Hzc] with ⟨-, Hr, Hrc⟩
    simp only [subslice, show sint.nat (W64 0) = 0 from rfl, List.take_zero, List.drop_zero]
    iapply HΦ
    iexists []
    iframe
    isplitr
    · unfold backing; ileft; ipureintro; rw [(slice_prefix_len _ _).1]
    ipureintro
    have he : xs = [] := List.eq_nil_of_length_eq_zero (by word)
    simp [he, natNormalized, natValue]
  rw [decide_eq_false zero]
  wp_auto
  by_cases one : x.len = W64 1
  · rw [decide_eq_true one]
    wp_auto
    rw [ite_eq_left (by word)]
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp (show xs.length = 1 by word)
    icases productOperand.words dx x [a] $$ Hx with ⟨Hx, Hclose⟩
    icases (half_words z zs).1 $$ Hz with ⟨Hlo, Hhi⟩
    icases read_operand z x zs [a] dx ax $$ [$Hlo $Hx] with ⟨Hx, Hret⟩
    wp_apply wp_load_slice_index x (sint.Z (W64 0)) [a] _ a (by decide) $$ [Hx] as Hx
    · iframe; ipureintro; rfl
    icases Hret $$ Hx with ⟨Hlo, Hx⟩
    ihave Hx := Hclose $$ Hx
    ihave Hz := (half_words z zs).2 $$ [$Hlo $Hhi]
    wp_method_call
    wp_auto
    wp_apply make z zs (W64 2) (by decide) (.inr (by decide)) z rfl rfl $$ [$Hz $Hzc]
      as %t ⟨%ts, Ht, Htc, Ho, Hoc, %ht⟩
    ihave Hb := backing.make z t zs (W64 2) (by intro h; rw [(ht.2 h).1, (slice_prefix_len _ _).1]) $$ [$Ho $Hoc]
    ihave %lt := ownSlice_len $$ Ht
    rw [ite_eq_left (by word)]
    wp_auto
    rw [ite_eq_left (by word)]
    wp_auto
    wp_apply wp_mulWW a a as %hi %lo %hprod
    wp_apply wp_store_slice_index t (sint.Z (W64 1)) ts hi $$ [Ht] as Ht
    · iframe; ipureintro; word
    wp_apply wp_store_slice_index t (sint.Z (W64 0)) _ lo $$ [Ht] as Ht
    · iframe; ipureintro; rw [List.length_set]; word
    wp_method_call
    wp_auto
    wp_apply norm t _ $$ [$Ht $Htc] as %r ⟨%rs, Hr, Hrc, %hr⟩
    ihave Hbr : backing t r $$ []
    · unfold backing; ileft; ipureintro; exact hr.1
    ihave Hb := backing.trans z t r wz $$ [$Hb $Hbr]
    iapply HΦ
    iexists rs
    iframe
    ipureintro
    refine ⟨hr.2.2.1, hr.2.2.2.trans ?_⟩
    have h2 : ts.length = 2 := by word
    match ts with
    | [_, _] => simpa [natValue] using hprod
    | [] | [_] | _::_::_::_ => simp at h2
  rw [decide_eq_false one]
  wp_auto
  wp_apply wp_alias z x
  open Classical in
    let recv := if apart (GF := GF) (hG := hG) z x then z else slice.nil
  icases square_destination z x zs xs dx ax (by word) recv rfl $$ [$Hz $Hzc $Hx]
    with ⟨%ws, %he, Hs, Hc, Hx, Hxc⟩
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
  wp_auto
  wp_method_call
  wp_auto
  wp_apply make recv ws (W64 2 * x.len) (by word) (.inr (by word)) recv rfl rfl $$ [$Hs $Hc]
    as %t ⟨%ts, Ht, Htc, Ho, Hoc, %ht⟩
  ihave Hb := backing.make recv t ws (W64 2 * x.len)
    (by intro h; rw [(ht.2 h).1, (slice_prefix_len _ _).1]) $$ [$Ho $Hoc]
  have hlen : sint.Z t.len = 2 * sint.Z x.len := by rw [ht.1]; word
  icases big_of_init $$ Hpkg with ⟨-, -, #Hbasic, -, #Hkar, -⟩
  wp_auto
  by_cases h12 : sint.Z x.len < sint.Z (W64 12)
  · rw [decide_eq_true h12]
    wp_auto
    rw [decide_eq_true (show sint.Z x.len < sint.Z (W64 80) by word)]
    wp_auto
    let dq := dx.getD (DFrac.own 1)
    obtain ⟨d, e, hde⟩ : ∃ d e : DFrac, dq = d • e := by
      cases dq with
      | own q => exact ⟨_, _, dfrac_own_half_half q⟩
      | discard => exact ⟨.discard, .discard, rfl⟩
      | ownDiscard q => exact ⟨.own q, .discard, rfl⟩
    have split := (ownSlice_dfractional (GF := GF) x xs).dfractional d e
    rw [← hde] at split
    icases split.1 $$ Hx with ⟨Hx, Hy⟩
    wp_apply wp_basicMul t x x ts xs xs d e (by omega) (by word) $$ [$Ht $Hx $Hy]
      as ⟨%out, Ht, Hx, Hy, %hv⟩
    ihave Hx := split.2 $$ [$Hx $Hy]
    wp_method_call
    wp_auto
    wp_apply norm t out $$ [$Ht $Htc] as %r ⟨%rs, Hr, Hrc, %hr⟩
    icases square_return z x recv t r zs xs dx ax he hr.1 $$ [$Hb $Hx $Hxc] with ⟨Hb, Hx⟩
    iapply HΦ
    iexists rs
    iframe
    ipureintro
    exact ⟨hr.2.2.1, hr.2.2.2.trans hv⟩
  rw [decide_eq_false h12]
  wp_auto
  wp_if_destruct
  focus
    wp_apply wp_get as %s Hstack
    let ptr := s
    have borrow := squareLoan.owned (GF := GF) ptr (W64 0) z x xs dx recv t he
  rotate_left
  focus
    have borrow := loan Hif recv t he
    irename Hp => Hstack
    let ptr := p
  rotate_left
  all_goals
    have dispatch := wp_square_own wp_basicSqr ptr _ recv t x ts xs (dx.getD (DFrac.own 1)) borrow
      hlen (by word) kar
    wp_if_destruct
    focus
      rw [ite_eq_left (show xs.length < 80 by word)] at dispatch
    rotate_left
    focus
      rw [ite_eq_right (show ¬ xs.length < 80 by word)] at dispatch
    all_goals
      wp_apply dispatch $$ [$Hstack $Hb $Ht $Htc $Hx $Hxc]
        as ⟨%out, Hstack, Hb, Ht, Htc, Hx, Hxc, %hv⟩
      first | rw (occs := .pos [2]) [method_unfold] | wp_method_call
      wp_auto
      wp_apply norm t out $$ [$Ht $Htc] as %r ⟨%rs, Hr, Hrc, %hr⟩
      icases square_return z x recv t r zs xs dx ax he hr.1 $$ [$Hb $Hx $Hxc] with ⟨Hb, Hx⟩
      try wp_apply wp_free ptr (W64 0) $$ [$Hstack]
      iapply HΦ
      iexists rs
      iframe
      ipureintro; exact ⟨hr.2.2.1, hr.2.2.2.trans hv⟩


theorem wp_magnitudeSqrAt
    (wp_alias : math.big.alias.spec (GF := GF) (hG := hG))
    (wp_make : nat.make.spec (GF := GF) (hG := hG))
    (wp_norm : nat.norm.spec (GF := GF) (hG := hG))
    (wp_mulWW : mulWW.spec (GF := GF) (hG := hG))
    (wp_basicMul : basicMul.spec (GF := GF) (hG := hG))
    (wp_basicSqr : basicSqr.spec (GF := GF) (hG := hG))
    (wp_get : getStack.spec (GF := GF) (hG := hG))
    (wp_free : stack.free.spec (GF := GF) (hG := hG))
    (p : Loc) (n : w64) (z x : GoSlice) (zs xs : List w64) (dx : Option DFrac)
    (ax : sameInput dx z x zs xs)
    (kar : 80 ≤ xs.length → ∀ N, equalSquare (GF := GF) (hG := hG) N) :
    magnitudeSqrAt (GF := GF) (hG := hG) p n z x zs xs dx := by
  have loan : p ≠ null → squareLoan p (optionalStack (GF := GF) p n) z x xs dx := by
    intro h
    unfold optionalStack
    rw [ite_eq_right h]
    apply squareLoan.owned
  iintro %Φ ⟨#Hpkg, Hp, Hz, Hzc, Hx⟩ HΦ
  wp_apply wp_square_lent wp_alias wp_make wp_norm wp_mulWW wp_basicMul wp_basicSqr wp_get wp_free
    p _ z x zs xs dx ax loan kar $$ [$Hp $Hz $Hzc $Hx] as %r ⟨%rs, Hp, -, Hr, Hrc, Hx, %hr⟩
  iapply HΦ
  iexists rs; iframe
  ipureintro; exact hr

theorem wp_magnitudeSqr
    (kar : ∀ N, equalSquare (GF := GF) (hG := hG) N)
    (wp_alias : math.big.alias.spec (GF := GF) (hG := hG))
    (wp_make : nat.make.spec (GF := GF) (hG := hG))
    (wp_norm : nat.norm.spec (GF := GF) (hG := hG))
    (wp_mulWW : mulWW.spec (GF := GF) (hG := hG))
    (wp_basicMul : basicMul.spec (GF := GF) (hG := hG))
    (wp_basicSqr : basicSqr.spec (GF := GF) (hG := hG))
    (wp_get : getStack.spec (GF := GF) (hG := hG))
    (wp_free : stack.free.spec (GF := GF) (hG := hG)) :
    magnitudeSqr (GF := GF) (hG := hG) := fun p n z x zs xs dx ax =>
  wp_magnitudeSqrAt wp_alias wp_make wp_norm wp_mulWW wp_basicMul wp_basicSqr wp_get wp_free
    p n z x zs xs dx ax (fun _ => kar)

omit package_sem in
theorem equalSquare_all
    (step : ∀ N, fixedSquare (GF := GF) (hG := hG) N →
      equalSquare (GF := GF) (hG := hG) (N+1))
    (sqr : ∀ N, fixedSquare (GF := GF) (hG := hG) N) :
    ∀ N, equalSquare (GF := GF) (hG := hG) N := by
  intro N p b F z x zs xs dx hl hn
  exact step N (sqr N) p b F z x zs xs dx hl (by omega)

end Perennial.math.big
