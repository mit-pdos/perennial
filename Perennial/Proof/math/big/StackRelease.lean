/-
Several live scratch temporaries can be released by a single deferred
restore, including across recursive calls that move the backing array.
-/
module

public import Perennial.Proof.math.big.Scratch
public import Perennial.Spec.math.big.stack__save
public import Perennial.Spec.math.big.stack__nat

@[expose] public section

noncomputable section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

theorem wp_save_after (wp_save : stack.save.spec (GF := GF) (hG := hG))
    (p : Loc) (s : GoSlice) :
    {{ (stackAfter p s : IProp GF) }}
      (App (Val (p @!! go.GoType.PointerType stack.ty @!! go!"save")) (Val #()))
    {{ RET #s.len; stackAfter p s }} := by
  iintro %Φ Hp HΦ
  icases (stackAfter_view p s).1 $$ Hp with ⟨%t, Hp, %he, Ht⟩
  wp_apply wp_save p t $$ Hp as Hp
  rw [he]
  iapply HΦ
  iapply (stackAfter_view p s).2
  iexists t
  iframe
  ipureintro; exact he


/-- An allocation after a nested call can start from a relocated stack.
In that case the new prefix is owned independently of the old live frame. -/
def stackExtension (s b r : GoSlice) : IProp GF :=
  iprop(∃ t : GoSlice, ⌜t.len = s.len⌝ ∗ stackExtra t b r ∗
    (⌜t = s⌝ ∨ ∃ ws : List w64, t ↦* ws))

theorem covers_extension (s b r : GoSlice) (F : IProp GF) (vs : List w64) (hc : covers s F) :
    covers b (iprop(stackExtension s b r ∗ F ∗ r ↦* vs)) := by
  unfold covers stackExtension
  iintro ⟨⟨%t, %he, Hextra, Hcopy⟩, HF, Hr⟩
  let G := iprop((⌜t = s⌝ ∨ ∃ ws : List w64, t ↦* ws) ∗ F)
  have ht : covers t G := by
    unfold covers G
    iintro ⟨(%ht | ⟨%ws, Ht⟩), HF⟩
    · subst t
      unfold covers at hc
      icases hc $$ HF with ⟨%ws, Hs, Hclose⟩
      iexists ws; iframe Hs
      iintro Hs
      ihave HF := Hclose $$ Hs
      iframe HF
      ileft; ipureintro; rfl
    iexists ws; iframe Ht
    iintro Ht
    iframe HF
    iright; iexists ws; iframe
  have h' := covers_push t b r G vs ht
  unfold covers G at h'
  icases h' $$ [$Hextra $Hcopy $HF $Hr] with ⟨%ws, Hb, Hclose⟩
  iexists ws; iframe Hb
  iintro Hb
  icases Hclose $$ Hb with ⟨Hextra, ⟨Hcopy, HF⟩, Hr⟩
  isplitl [Hextra Hcopy]; rotate_left
  · iframe
  iexists t
  iframe
  ipureintro; exact he

theorem release_extension (s b r : GoSlice) (vs : List w64) :
    (stackExtension s b r ∗ r ↦* vs : IProp GF) ⊢ stackRelease s b := by
  unfold stackExtension
  iintro ⟨⟨%t, %he, Hextra, Hcopy⟩, Hr⟩
  ihave Hrel := release_extra t b r vs $$ [$Hextra $Hr]
  iunfold stackRelease at Hrel
  icases Hrel with ⟨%hb, Hrel⟩
  unfold stackRelease
  isplit
  · ipureintro; rw [← he]; exact hb
  iintro %w %hw Hw
  ihave Ht : (stackView t (slice.slice w w64 (W64 0) t.len) : IProp GF) $$ [Hrel Hw]
  · iapply Hrel
    · ipureintro; exact hw
    iframe
  rw [← he]
  unfold stackView
  icases Ht with ⟨Hc, (%ht | Hws)⟩
  · rw [ht]
    iframe
  iframe Hc
  iright; iexact Hws

theorem wp_push_after (wp_nat : stack.nat.spec (GF := GF) (hG := hG))
    (p : Loc) (s : GoSlice) (F : IProp GF) (n : w64) (hn : 0 ≤ sint.Z n)
    (hb : sint.Z n + 3 < 2^63) (hc : covers s F) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ stackAfter p s ∗ F }}
      (App (Val (p @!! go.GoType.PointerType stack.ty @!! go!"nat")) (Val #n))
    {{ (r : GoSlice), RET #r; ∃ (vs : List w64) (b : GoSlice),
        r ↦* vs ∗ ⌜r.len = n ∧ r.cap = n⌝ ∗ stackTop p b ∗ stackExtension s b r ∗ F }} := by
  iintro %Φ ⟨#Hpkg, Hp, HF⟩ HΦ
  icases (stackAfter_view p s).1 $$ Hp with ⟨%t, Hp, %he, Hview⟩
  iunfold stackView at Hview
  icases Hview with ⟨Hcap, Hcopy⟩
  ihave Htop : (stackTop p t : IProp GF) $$ [Hp Hcap]
  · unfold stackTop; iframe
  icases Hcopy with (%ht | ⟨%ws, Ht⟩)
  · subst t
    unfold covers at hc
    icases hc $$ HF with ⟨%ws, Ht, Hclose⟩
    wp_apply wp_nat p s ws n hn hb $$ [$Htop $Ht] as %r ⟨%vs, %b, Hr, -, %hr, Hp, Ht, He⟩
    ihave HF := Hclose $$ Ht
    iapply HΦ
    iexists vs, b
    iframe Hr Hp HF
    isplit
    · ipureintro; exact ⟨hr.1, hr.2.1⟩
    unfold stackExtension
    iexists s; iframe
    isplit; · ipureintro; rfl
    ileft; ipureintro; rfl
  wp_apply wp_nat p t ws n hn hb $$ [$Htop $Ht] as %r ⟨%vs, %b, Hr, -, %hr, Hp, Ht, He⟩
  iapply HΦ
  iexists vs, b
  iframe Hr Hp HF
  isplit
  · ipureintro; exact ⟨hr.1, hr.2.1⟩
  unfold stackExtension
  iexists t; iframe
  ipureintro; exact he

end Perennial.math.big
