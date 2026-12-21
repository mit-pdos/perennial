/- Signed intermediates in the multiprecision GCD algorithm. -/
module

public import Perennial.Proof.math.big.ArithmeticInputs

@[expose] public section

noncomputable section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

def signedWord (neg : Bool) (w : w64) : Int := if neg then -uint.Z w else uint.Z w

theorem signed_scale (b neg : Bool) (w : w64) (x m n : Int)
    (hx : x = if b then -m else m) (hn : n = m * uint.Z w + uint.Z (W64 0)) :
    x * signedWord neg w = if b != neg then -n else n := by
  cases b <;> cases neg <;>
    simp only [hx, hn, signedWord, show uint.Z (W64 0) = 0 from rfl, Int.add_zero,
      Bool.false_eq_true, ↓reduceIte, Int.neg_mul, Int.mul_neg, Int.neg_neg] <;> rfl

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- mulW writes the sign even for a zero product. The magnitude remains normalized. -/
def signedInt (p : Loc) (x : Int) : IProp GF :=
  iprop(∃ (a : Int') (ws : List w64), p ↦ a ∗ a.abs' ↦* ws ∗ ownSliceCap w64 a.abs' (DFrac.own 1) ∗
    ⌜(x = if a.neg' then -natValue ws else natValue ws) ∧ natNormalized ws⌝)

theorem signed_of_own (p : Loc) (x : Int) :
    (ownInt p x : IProp GF) ⊢ signedInt p x := by
  unfold ownInt signedInt
  iintro ⟨%a, %ws, Hp, Hw, Hc, %h⟩
  iexists a, ws
  iframe
  ipureintro; exact ⟨h.1, h.2.1⟩

theorem signed_nonzero (p : Loc) (x : Int) (hne : x ≠ 0) :
    (signedInt p x : IProp GF) ⊢ ownInt p x := by
  unfold ownInt signedInt
  iintro ⟨%a, %ws, Hp, Hw, Hc, %h⟩
  iexists a, ws
  iframe
  ipureintro
  refine ⟨h.1, h.2, ?_⟩
  intro e
  have hh := h.1
  simp [e, natValue] at hh
  contradiction

theorem arithmetic_signed (p r : Loc) (x y : Int) :
    (signedInt p x ∗ signedInt r y : IProp GF) ⊢ arithmeticInputs p p r x y (signedInt r y) := by
  unfold signedInt arithmeticInputs
  iintro ⟨⟨%a, %ws, Hp, Hw, Hwc, %hx⟩, %b, %ys, Hr, Hy, Hyc, %hy⟩
  iexists a, a, b, ws, ws, ys, none, some (DFrac.own 1), DFrac.own 1, DFrac.own 1
  simp only [operand]
  iframe Hp Hr Hw Hwc Hy
  isplitl
  · iintro Hp Hr
    iframe Hp
    iintro _ Hy
    iexists b, ys
    iframe
    ipureintro; exact hy
  ipureintro
  exact ⟨by simp [sameInput], by simp [sameInput], hx.2, hy.2, hx.1, hy.1⟩

theorem signedInt_ne (p q : Loc) (x y : Int) :
    (signedInt p x ∗ signedInt q y : IProp GF) ⊢ ⌜p ≠ q⌝ := by
  by_cases h : p = q
  · subst q
    unfold signedInt
    iintro ⟨⟨%a, %ws, Hp, -⟩, %b, %vs, Hq, -⟩
    ihave Hp := typedPointsto_split _ _ _ $$ Hp
    ihave Hq := typedPointsto_split _ _ _ $$ Hq
    simp only [TypedPointsto.typedPointstoDef]
    icases Hp with ⟨Hp, -⟩
    icases Hq with ⟨Hq, -⟩
    simp only [typedPointsto_unseal, typedPointstoWrap, typedPointstoDef_heap]
    icases Hp with ⟨Hp, -⟩
    icases Hq with ⟨Hq, -⟩
    icombine Hp Hq gives %hc
    exact absurd (DFrac.valid_own_op hc.1) (by simp)
  iintro _
  ipureintro; exact h

end Perennial.math.big
