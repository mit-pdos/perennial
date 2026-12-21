/- Retaining the divisor across a call to QuoRem. -/
module

public import Perennial.Proof.math.big.Euclidean

@[expose] public section

noncomputable section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

def receiverSlot (p r : Loc) (z : Int) : IProp GF :=
  if p = r then iprop(True) else ownInt p z

def savedDivisor (p r l : Loc) (y : Int) : IProp GF :=
  if p ≠ r ∧ l = r then iprop(True) else ownInt l y

theorem binary_divisor (p q r : Loc) (x y : Int) :
    (binaryInputs p q r x y : IProp GF) ⊢
    ∃ z : Int, ownInt r y ∗ receiverSlot p r z ∗ (ownInt r y -∗ receiverSlot p r z -∗ binaryInputs p q r x y) := by
  unfold binaryInputs receiverSlot
  iintro ⟨Hq, Hr, Hp⟩
  by_cases h : q = r
  · subst q
    simp only [↓reduceIte, or_self]
    icases Hr with %he
    subst x
    by_cases j : p = r
    · simp only [ite_eq_left j]
      iexists 0
      iframe Hq Hp
      iintro Hr Hp
      iframe Hr Hp
    simp only [ite_eq_right j]
    icases Hp with ⟨%z, Hp⟩
    iexists z
    iframe Hq Hp
    iintro Hr Hp
    iframe Hr
    isplitr
    · ipureintro; trivial
    iexists z; iframe
  simp only [h, ↓reduceIte]
  by_cases k : p = q
  · subst p
    simp only [h, ↓reduceIte, _root_.true_or]
    iexists x
    iframe Hr Hq
    iintro Hr Hq
    iframe
  simp only [k, _root_.false_or]
  by_cases j : p = r
  · simp only [ite_eq_left j]
    iexists 0
    iframe Hr Hp
    iintro Hr Hp
    iframe
  simp only [ite_eq_right j]
  icases Hp with ⟨%z, Hp⟩
  iexists z
  iframe Hr Hp
  iintro Hr Hp
  iframe Hq Hr
  iexists z; iframe

theorem kept_divisor (p q r l : Loc) (x y : Int) (he : q = r → x = y) :
    (savedDivisor p r l y ∗ keptInputs p q r x y : IProp GF) ⊢
    ownInt l y ∗ (ownInt l y -∗ keptInputs p q r x y) := by
  unfold savedDivisor keptInputs
  split
  · rename_i h
    obtain ⟨hp, rfl⟩ := h
    by_cases h : q = l
    · subst q
      specialize he rfl
      subst x
      simp only [hp, ↓reduceIte, _root_.or_true]
      iintro ⟨-, Hx, -⟩
      iframe Hx
      iintro Hx; iframe
    simp only [hp, h, ↓reduceIte, _root_.false_or]
    iintro ⟨-, Hq, Hr⟩
    iframe Hr
    iintro Hr; iframe
  iintro ⟨Hs, H⟩
  iframe Hs
  iintro _; iframe


theorem binary_agree (p q r : Loc) (x y : Int) :
    (binaryInputs p q r x y : IProp GF) ⊢ ⌜q = r → x = y⌝ := by
  unfold binaryInputs
  by_cases h : q = r
  · simp only [h, ↓reduceIte]
    iintro ⟨-, %he, -⟩
    ipureintro; simp [he]
  iintro _
  ipureintro; exact fun he => absurd he h

theorem adjust_inputs (p l : Loc) (x y : Int) :
    (ownInt p x ∗ ownInt l y : IProp GF) ⊢
    binaryInputs p p l x y ∗ (keptInputs p p l x y -∗ ownInt l y) := by
  iintro ⟨Hp, Hl⟩
  ihave %h := ownInt_ne p l x y $$ [$Hp $Hl]
  simp only [binaryInputs, keptInputs, h, ↓reduceIte, _root_.true_or, _root_.false_or]
  iframe Hp Hl
  iintro ⟨-, Hl⟩
  iframe

end Perennial.math.big
