/- DivMod saves y when the quotient may overwrite it. Its modulus
destination must not replace y before the Euclidean correction. -/
module

public import Perennial.Proof.math.big.SavedDivisor

@[expose] public section

noncomputable section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

theorem division_agree (p t q r : Loc) (x y : Int) :
    (divisionInputs p t q r x y : IProp GF) ⊢ ⌜q = r → x = y⌝ := by
  unfold divisionInputs
  by_cases h : q = r
  · simp only [h, ↓reduceIte]
    iintro ⟨%u, %v, -, -, -, %he⟩
    ipureintro; simp [he]
  iintro _
  ipureintro; exact fun he => absurd he h

theorem division_divisor (p t q r : Loc) (x y : Int) (ht : t ≠ r) :
    (divisionInputs p t q r x y : IProp GF) ⊢
    ∃ z : Int, ownInt r y ∗ receiverSlot p r z ∗
      (ownInt r y -∗ receiverSlot p r z -∗ divisionInputs p t q r x y) := by
  unfold divisionInputs divisionSource receiverSlot
  iintro ⟨%u, %v, Hp, Ht, Hq, Hr⟩
  by_cases h : q = r
  · subst q
    simp only [↓reduceIte, Ne.symm ht]
    icases Hr with %he
    subst x
    iexists u
    by_cases k : p = r
    · subst p
      simp only [↓reduceIte]
      icases Hq with %hu
      subst u
      iframe Hp
      isplitr
      · ipureintro; trivial
      iintro Hp _
      iexists y, v
      iframe Hp Ht
      isplitr <;> ipureintro <;> trivial
    simp only [k, Ne.symm k, ↓reduceIte]
    iframe Hq Hp
    iintro Hq Hp
    iexists u, v
    iframe
  simp only [h, Ne.symm ht, ↓reduceIte]
  iexists u
  by_cases k : p = r
  · subst p
    simp only [↓reduceIte]
    icases Hr with %hu
    subst u
    iframe Hp
    isplitr
    · ipureintro; trivial
    iintro Hp _
    iexists y, v
    iframe
    ipureintro; rfl
  simp only [k, Ne.symm k, ↓reduceIte]
  iframe Hr Hp
  iintro Hr Hp
  iexists u, v
  iframe

theorem kept_modulus_divisor (p t q r l : Loc) (x y : Int) (he : q = r → x = y) (ht : t ≠ r) :
    (savedDivisor p r l y ∗ divisionKept p t q r x y : IProp GF) ⊢
    ownInt l y ∗ (ownInt l y -∗ divisionKept p t q r x y) := by
  unfold savedDivisor divisionKept
  split
  · rename_i h
    obtain ⟨hp, rfl⟩ := h
    by_cases h : q = l
    · subst q
      specialize he rfl
      subst x
      simp only [Ne.symm hp, Ne.symm ht, ↓reduceIte, _root_.true_or, _root_.false_or]
      iintro ⟨-, Hx, -⟩
      iframe Hx
      iintro Hx; iframe
    simp only [Ne.symm hp, Ne.symm ht, h, ↓reduceIte, _root_.false_or]
    iintro ⟨-, Hq, Hr⟩
    iframe Hr
    iintro Hr; iframe
  iintro ⟨Hs, H⟩
  iframe Hs
  iintro _; iframe


end Perennial.math.big
