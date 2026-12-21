/-
Changing the capacity of a scratch slice does not change its words.
-/
module

public import Perennial.Proof.math.big.Operand
public import Perennial.Spec.math.big.stack__restore

@[expose] public section

noncomputable section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

theorem round_stack (n : w64) (hn : 0 ≤ sint.Z n) (hb : sint.Z n + 3 < 2 ^ 63) :
    sint.Z n ≤ sint.Z ((n + W64 3) &&& ~~~W64 3) ∧
    sint.Z ((n + W64 3) &&& ~~~W64 3) ≤ sint.Z n + 3 := by
  let w := n + W64 3
  have hq : (w &&& ~~~W64 3).toNat / 4 = w.toNat / 4 := by
    change _ / 2^2 = _ / 2^2
    rw [BitVec.toNat_and, Nat.and_div_two_pow]
    exact Nat.and_two_pow_sub_one_of_lt_two_pow (n := 62) (by have := w.isLt; omega)
  have hr : (w &&& ~~~W64 3).toNat % 4 = 0 := by
    change _ % 2^2 = 0
    rw [BitVec.toNat_and, Nat.and_mod_two_pow, show (~~~W64 3).toNat % 2^2 = 0 from rfl, Nat.and_zero]
  have he : (w &&& ~~~W64 3).toNat = w.toNat / 4 * 4 := by omega
  unfold w at he
  word

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

theorem limit_capacity (s r : GoSlice) (ws : List w64)
    (hp : r.ptr = s.ptr) (hl : r.len = s.len) (hc : r.cap = r.len) :
    (s ↦* ws : IProp GF) ⊢ r ↦* ws ∗ □ (∀ vs : List w64, r ↦* vs -∗ s ↦* vs) := by
  rw [ownSlice_unseal]
  unfold ownSliceDef
  iintro (%he | ⟨Hs, %hw⟩)
  · have hr : r = s := by
      obtain ⟨rfl, _⟩ := he
      cases r
      simp [slice.nil] at hp hl hc ⊢
      grind
    subst r
    isplitr
    · ileft; ipureintro; exact he
    imodintro
    iintro %vs Hr
    iexact Hr
  ihave %hn := typedPointsto_not_null $$ Hs
  isplitl [Hs]
  · iright
    rw [hc, hp, hl]
    iframe
    ipureintro
    omega
  imodintro
  iintro %vs (%he | ⟨Hr, -⟩)
  · apply False.elim
    apply hn
    rw [← hp, he.1]
    rfl
  iright
  rw [hp, hl]
  iframe
  ipureintro
  exact hw

/-- The header and unused capacity can be held separately from live scratch words. -/
def stackTop (p : Loc) (b : GoSlice) : IProp GF :=
  iprop(p ↦ stack.mk b ∗ ownSliceCap w64 b (DFrac.own 1))

/-- A growth may have copied the old prefix to a new backing array. In either
case the caller keeps its original words and can use the new region independently. -/
def stackExtra (s b r : GoSlice) : IProp GF :=
  iprop(∃ (k : w64) (pad : List w64),
    ⌜0 ≤ sint.Z s.len ∧ sint.Z s.len ≤ sint.Z k ∧ sint.Z k ≤ sint.Z b.len ∧
      r = slice.fullSlice b w64 s.len k k⌝ ∗
    □ (∀ vs : List w64, r ↦* vs -∗ slice.slice b w64 s.len k ↦* vs) ∗
    slice.slice b w64 k b.len ↦* pad ∗
    (⌜slice.slice b w64 (W64 0) s.len = s⌝ ∨
      ∃ xs : List w64, slice.slice b w64 (W64 0) s.len ↦* xs))

/-- The old backing array is still current, or the stack has its own copy. -/
def stackAfter (p : Loc) (s : GoSlice) : IProp GF :=
  iprop(stackTop p s ∨ ownStack p s.len)

/-- The caller can lend the live stack prefix to Grow, then recover the frame. -/
def covers (s : GoSlice) (F : IProp GF) : Prop :=
  F ⊢ ∃ ws : List w64, s ↦* ws ∗ (s ↦* ws -∗ F)

/-- Reassemble the live prefix just for the duration of a nested allocation.
The temporary may have changed since allocation, including all its words. -/
theorem covers_push (s b r : GoSlice) (F : IProp GF) (vs : List w64) (h : covers s F) :
    covers b (iprop(stackExtra s b r ∗ F ∗ r ↦* vs)) := by
  unfold covers at *
  unfold stackExtra
  iintro ⟨⟨%k, %pad, %hb, #Hback, Hhi, Hlo⟩, HF, Hr⟩
  ihave Hlo : (∃ xs : List w64, slice.slice b w64 (W64 0) s.len ↦* xs ∗
      (slice.slice b w64 (W64 0) s.len ↦* xs -∗
        (⌜slice.slice b w64 (W64 0) s.len = s⌝ ∨
         ∃ ys : List w64, slice.slice b w64 (W64 0) s.len ↦* ys) ∗ F) : IProp GF) $$ [Hlo HF]
  · icases Hlo with (%he | ⟨%xs, Hxs⟩)
    · icases h $$ HF with ⟨%xs, Hxs, Hclose⟩
      iexists xs
      rw [he]
      iframe Hxs
      iintro Hxs
      isplitr
      · ileft; ipureintro; rfl
      iapply Hclose; iframe
    iexists xs
    iframe Hxs
    iintro Hxs
    iframe HF
    iright; iexists xs; iframe
  icases Hlo with ⟨%xs, Hlo, Hclose⟩
  ihave Hmid := Hback $$ Hr
  ihave %ll := ownSlice_len $$ Hlo
  ihave %lm := ownSlice_len $$ Hmid
  have lx : xs.length = sint.nat s.len := ll.1.trans (congrArg sint.nat (slice_prefix_len _ _).1)
  have lk : (xs ++ vs).length = sint.nat k := by
    rw [List.length_append, lx, lm.1]
    change sint.nat s.len + sint.nat (k - s.len) = _
    word
  have split := ownSlice_slice (GF := GF) s.len k b (DFrac.own 1) (xs ++ vs ++ pad)
    ⟨hb.1, hb.2.1, hb.2.2.1⟩
  rw [subslice, List.take_left' lk, List.drop_left' lx, List.drop_left' lk,
    List.append_assoc, List.take_left' lx] at split
  iexists xs ++ vs ++ pad
  rw [List.append_assoc]
  isplitl [Hlo Hmid Hhi]
  · iapply split.2; iframe
  iintro Hb
  icases split.1 $$ Hb with ⟨Hlo, Hmid, Hhi⟩
  icases Hclose $$ Hlo with ⟨Hlo, HF⟩
  icases limit_capacity _ r vs (by rw [hb.2.2.2]; rfl) (by rw [hb.2.2.2]; rfl)
    (by rw [hb.2.2.2]; rfl) $$ Hmid with ⟨Hr, -⟩
  iframe HF Hr
  iexists k, pad
  iframe Hhi Hlo Hback
  ipureintro; exact hb


/-- The saved prefix is still live or the allocator made its own copy. -/
def stackView (s t : GoSlice) : IProp GF :=
  iprop(ownSliceCap w64 t (DFrac.own 1) ∗ (⌜t = s⌝ ∨ ∃ ws : List w64, t ↦* ws))

theorem stackAfter_view (p : Loc) (s : GoSlice) :
    stackAfter (GF := GF) p s ⊣⊢
      ∃ t : GoSlice, p ↦ stack.mk t ∗ ⌜t.len = s.len⌝ ∗ stackView s t := by
  unfold stackAfter stackTop ownStack stackView
  constructor
  · iintro (⟨Hp, Hc⟩ | ⟨%t, %ws, Hp, Ht, Hc, %he⟩)
    · iexists s
      iframe
      isplit; · ipureintro; rfl
      ileft; ipureintro; rfl
    iexists t.w'
    iframe
    ipureintro; exact he
  iintro ⟨%t, Hp, %he, Hc, (%ht | ⟨%ws, Ht⟩)⟩
  · subst t; ileft; iframe
  iright
  iexists stack.mk t, ws
  iframe
  ipureintro; exact he

/-- The resources required to shorten the stack from b to s, without
performing an intermediate store to its header. -/
def stackRelease (s b : GoSlice) : IProp GF :=
  iprop(⌜0 ≤ sint.Z s.len ∧ sint.Z s.len ≤ sint.Z b.len⌝ ∗
    ∀ t : GoSlice, ⌜t.len = b.len⌝ -∗ stackView b t -∗
      stackView s (slice.slice t w64 (W64 0) s.len))

theorem stackRelease.trans (s b c : GoSlice) :
    (stackRelease s b ∗ stackRelease b c : IProp GF) ⊢ stackRelease s c := by
  unfold stackRelease
  iintro ⟨⟨%hb, Hab⟩, ⟨%hc, Hbc⟩⟩
  isplit
  · ipureintro; omega
  iintro %t %he Ht
  ihave Hb : (stackView b (slice.slice t w64 (W64 0) b.len) : IProp GF) $$ [Ht Hbc]
  · iapply Hbc
    · ipureintro; exact he
    iframe
  have hs := slice_slice_zero (V := w64) t b.len (W64 0) s.len (by decide)
  rw [← hs]
  iapply Hab
  · ipureintro; exact (slice_prefix_len _ _).1
  iframe


theorem release_extra (s b r : GoSlice) (vs : List w64) :
    (stackExtra s b r ∗ r ↦* vs : IProp GF) ⊢ stackRelease s b := by
  unfold stackExtra stackRelease stackView
  iintro ⟨⟨%k, %pad, %hb, #Hback, Hhi, Hlo⟩, Hvs⟩
  isplit
  · ipureintro; omega
  iintro %t %he ⟨Hc, (%ht | ⟨%ws, Ht⟩)⟩
  · subst t
    ihave Hvs := Hback $$ Hvs
    ihave %hv := ownSlice_len $$ Hvs
    ihave Htail := ownSlice_combine k b _ vs pad s.len b.len
      ⟨by rw [hv.1]; change sint.nat (k - s.len) = _; word, hb.1, hb.2.1, hb.2.2.1⟩ $$ Hvs
    ihave Htail := Htail $$ Hhi
    ihave Hc := ownSlice_slice_absorb_capacity b _ (W64 0) s.len
      ⟨by decide, by word, by omega⟩ $$ [$Htail $Hc]
    iframe
  icases ownSlice_slice_with_cap (W64 0) s.len t ws ⟨by decide, by word, by word⟩
    $$ [$Ht $Hc] with ⟨-, Hr, Hrc⟩
  iframe Hrc
  iright; iexists _; iframe

theorem wp_release (wp_restore : stack.restore.spec (GF := GF) (hG := hG))
    (p : Loc) (s b : GoSlice) :
    {{ (stackAfter p b ∗ stackRelease s b : IProp GF) }}
      (App (Val (p @!! go.GoType.PointerType stack.ty @!! go!"restore")) (Val #s.len))
    {{ RET #(); stackAfter p s }} := by
  unfold stackRelease
  iintro %Φ ⟨Hp, %hb, Hrel⟩ HΦ
  icases (stackAfter_view p b).1 $$ Hp with ⟨%t, Hp, %he, Ht⟩
  iunfold stackView at Ht
  icases Ht with ⟨Hc, Ht⟩
  ihave %hw := ownSliceCap_wf $$ Hc
  wp_apply wp_restore p t s.len hb.1 (by rw [he]; omega) hw.2 $$ Hp as Hp
  iapply HΦ
  iapply (stackAfter_view p s).2
  iexists _
  iframe Hp
  isplit; · ipureintro; exact (slice_prefix_len _ _).1
  iapply Hrel
  · ipureintro; exact he
  unfold stackView; iframe

theorem wp_pop (wp_restore : stack.restore.spec (GF := GF) (hG := hG))
    (p : Loc) (s b r : GoSlice) (vs : List w64) :
    {{ (stackAfter p b ∗ stackExtra s b r ∗ r ↦* vs : IProp GF) }}
      (App (Val (p @!! go.GoType.PointerType stack.ty @!! go!"restore")) (Val #s.len))
    {{ RET #(); stackAfter p s }} := by
  iintro %Φ ⟨Hp, He, Hr⟩ HΦ
  ihave Hrel := release_extra s b r vs $$ [$He $Hr]
  wp_apply wp_release wp_restore p s b $$ [$Hp $Hrel] as Hp
  iapply HΦ; iframe

end Perennial.math.big
