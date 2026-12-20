/- Fractional contracts for arithmetic on big.Int. -/
module

public import Perennial.Proof.math.big.Fractional
public import Perennial.Proof.math.big.ArithmeticInputs

@[expose] public section

noncomputable section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

theorem arithmetic_frac (p q r : Loc) (z x y : Int) (d e : DFrac) :
    (fracInputs p q r z x y d e : IProp GF) ⊢
      arithmeticInputs p q r x y (fracKept p q r x y d e) := by
  unfold fracInputs fracKept
  by_cases hq : p = q
  · subst q
    simp only [↓reduceIte]
    iintro ⟨Hp, %he, Hr⟩
    subst x
    by_cases hr : p = r
    · subst r
      simp only [↓reduceIte]
      icases Hr with %h
      subst y
      have h := arithmetic_binary (GF := GF) p p p z z
      simp [binaryInputs, keptInputs] at h
      iapply h; iframe; isplit <;> itrivial
    simp only [hr, ↓reduceIte, arithmeticInputs, ownInt]
    icases Hp with ⟨%a, %ws, Hp, Hw, Hc, %hz⟩
    icases Hr with ⟨%c, %ys, Hr, Hy, Hyc, %hy⟩
    iexists a, a, c, ws, ws, ys, none, some e, DFrac.own 1, e
    simp only [operand]
    iframe Hp Hr Hw Hc Hy
    isplitl
    · iintro Hp Hr
      iframe Hp
      iintro _ Hy
      isplitr
      · ipureintro; trivial
      iexists c, ys; iframe; ipureintro; exact hy
    ipureintro
    exact ⟨by simp [sameInput], by simp [sameInput], hz.2.1, hy.2.1, hz.1, hy.1⟩
  simp only [hq, ↓reduceIte, arithmeticInputs, ownInt]
  iintro ⟨⟨%a, %ws, Hp, Hw, Hc, %hz⟩, ⟨%b, %xs, Hq, Hx, Hxc, %hx⟩, Hr⟩
  by_cases hr : p = r
  · subst r
    simp only [↓reduceIte]
    icases Hr with %he
    subst y
    iexists a, b, a, ws, xs, ws, some d, none, d, DFrac.own 1
    simp only [operand]
    iframe Hq Hp Hw Hc Hx
    isplitr
    · itrivial
    isplitl
    · iintro Hq Hp
      iframe Hp
      iintro Hx _
      isplitl
      · iexists b, xs; iframe; ipureintro; exact hx
      ipureintro; trivial
    ipureintro
    exact ⟨by simp [sameInput], by simp [sameInput], hx.2.1, hz.2.1, hx.1, hz.1⟩
  simp only [hr, ↓reduceIte]
  icases Hr with ⟨%c, %ys, Hr, Hy, Hyc, %hy⟩
  iexists a, b, c, ws, xs, ys, some d, some e, d, e
  simp only [operand]
  iframe Hq Hr Hw Hc Hx Hy
  isplitl
  · iintro Hq Hr
    iframe Hp
    iintro Hx Hy
    isplitl [Hq Hx Hxc]
    · iexists b, xs; iframe; ipureintro; exact hx
    iexists c, ys; iframe; ipureintro; exact hy
  ipureintro
  exact ⟨by simp [sameInput], by simp [sameInput], hx.2.1, hy.2.1, hx.1, hy.1⟩

/-- The multiplication dispatcher reads just one argument when squaring.
Keep the other share in the frame in that case. -/
theorem pack_frac (p q r : Loc) (z x y : Int) (d e : DFrac) :
    (fracInputs p q r z x y d e : IProp GF) ⊢
      ∃ (f g : DFrac), ⌜(p = q → f = .own 1) ∧ (p = r → g = .own 1)⌝ ∗
        binaryInputs p q r x y f g ∗ (keptInputs p q r x y f g -∗ fracKept p q r x y d e) := by
  unfold fracInputs fracKept binaryInputs keptInputs
  by_cases hq : p = q
  · subst q
    simp only [↓reduceIte, _root_.true_or, _root_.or_self]
    iintro ⟨Hp, %h, Hr⟩
    subst x
    by_cases hr : p = r
    · subst r
      iexists DFrac.own 1, DFrac.own 1
      simp; iframe; iintro H; iexact H
    iexists DFrac.own 1, e
    simp [hr]; iframe; iintro H; iexact H
  by_cases hr : p = r
  · subst r
    simp [hq, Ne.symm hq]
    iintro ⟨Hp, Hq, %h⟩
    subst y
    iexists d, DFrac.own 1
    simp; iframe; iintro H; iexact H
  simp [hq, hr]
  iintro ⟨Hp, Hq, Hr⟩
  iexists d, e
  by_cases same : q = r
  · subst r
    icombine Hq Hr gives %h
    simp [h]
    iframe Hq
    isplitl [Hp]
    · isplitr; · itrivial
      iexists z; iframe
    iintro ⟨Hq, -⟩; iframe
  simp [same]
  iframe Hq Hr
  isplitl [Hp]
  · iexists z; iframe
  iintro H; iexact H

section calls
variable {name : GoString} {op : Int → Int → Int}

/-- Neither argument aliases the receiver. The inputs may still alias one another. -/
theorem wp_into (spec : fracBinary (GF := GF) name op)
    (p q r : Loc) (z x y : Int) (d : DFrac := .own 1) (e : DFrac := .own 1) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ ownInt p z ∗ ownInt q x d ∗ ownInt r y e }}
      (App (App (Val (p @!! go.GoType.PointerType Int'.ty @!! name)) (Val #q)) (Val #r))
    {{ RET #p; ownInt p (op x y) ∗ ownInt q x d ∗ ownInt r y e }} := by
  iintro %Φ ⟨#Hpkg, Hp, Hq, Hr⟩ HΦ
  ihave %pq := ownInt_ne_frac p q _ _ _ $$ [$Hp $Hq]
  ihave %pr := ownInt_ne_frac p r _ _ _ $$ [$Hp $Hr]
  specialize spec p q r z x y d e
  simp only [fracInputs, fracKept, pq, pr, ↓reduceIte] at spec
  wp_apply spec $$ [$Hp $Hq $Hr] as H
  iapply HΦ; iexact H

theorem wp_left (spec : fracBinary (GF := GF) name op)
    (p r : Loc) (x y : Int) (e : DFrac := .own 1) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ ownInt p x ∗ ownInt r y e }}
      (App (App (Val (p @!! go.GoType.PointerType Int'.ty @!! name)) (Val #p)) (Val #r))
    {{ RET #p; ownInt p (op x y) ∗ ownInt r y e }} := by
  iintro %Φ ⟨#Hpkg, Hp, Hr⟩ HΦ
  ihave %pr := ownInt_ne_frac p r _ _ _ $$ [$Hp $Hr]
  specialize spec p p r x x y (.own 1) e
  simp [fracInputs, fracKept, pr] at spec
  wp_apply spec $$ [Hp Hr] as ⟨Hp, -, Hr⟩
  · iframe
  iapply HΦ; iframe

theorem wp_right (spec : fracBinary (GF := GF) name op)
    (p q : Loc) (x y : Int) (d : DFrac := .own 1) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ ownInt p y ∗ ownInt q x d }}
      (App (App (Val (p @!! go.GoType.PointerType Int'.ty @!! name)) (Val #q)) (Val #p))
    {{ RET #p; ownInt p (op x y) ∗ ownInt q x d }} := by
  iintro %Φ ⟨#Hpkg, Hp, Hq⟩ HΦ
  ihave %pq := ownInt_ne_frac p q _ _ _ $$ [$Hp $Hq]
  specialize spec p q p y x y d (.own 1)
  simp [fracInputs, fracKept, pq] at spec
  wp_apply spec $$ [Hp Hq] as ⟨Hp, Hq, -⟩
  · iframe
  iapply HΦ; iframe

theorem wp_self (spec : fracBinary (GF := GF) name op) (p : Loc) (x : Int) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ ownInt p x }}
      (App (App (Val (p @!! go.GoType.PointerType Int'.ty @!! name)) (Val #p)) (Val #p))
    {{ RET #p; ownInt p (op x x) }} := by
  iintro %Φ ⟨#Hpkg, Hp⟩ HΦ
  specialize spec p p p x x x (.own 1) (.own 1)
  simp [fracInputs, fracKept] at spec
  wp_apply spec $$ [Hp] as ⟨Hp,-⟩
  · iframe; isplit <;> itrivial
  iapply HΦ; iframe

theorem wp_same_input (spec : fracBinary (GF := GF) name op) (p q : Loc) (z x : Int) (d : DFrac := .own 1) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ ownInt p z ∗ ownInt q x d }}
      (App (App (Val (p @!! go.GoType.PointerType Int'.ty @!! name)) (Val #q)) (Val #q))
    {{ RET #p; ownInt p (op x x) ∗ ownInt q x d }} := by
  iintro %Φ ⟨#Hpkg, Hp, Hq⟩ HΦ
  obtain ⟨f, hf⟩ := split_share d
  have split : (ownInt q x d : IProp GF) ⊣⊢ ownInt q x f ∗ ownInt q x f := by
    rw [hf]
    exact (ownInt_dfractional _ _).dfractional _ _
  icases split.1 $$ Hq with ⟨Hq, Hr⟩
  wp_apply wp_into spec p q q z x x f f
    $$ [$Hp $Hq $Hr] as ⟨Hp, Hq, Hr⟩
  iapply HΦ; iframe Hp
  iapply split.2; iframe

end calls

end Perennial.math.big
