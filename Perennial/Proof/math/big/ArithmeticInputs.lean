/- A read-only operand, such as intOne, need not be owned exclusively. -/
module

public import Perennial.Proof.math.big.Binary

@[expose] public section

noncomputable section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

def arithmeticInputs (p q r : Loc) (x y : Int) (R : IProp GF) : IProp GF :=
  iprop(∃ (a b c : Int') (ws xs ys : List w64) (dx dy : Option DFrac) (fq fr : DFrac),
        q ↦{fq} b ∗ r ↦{fr} c ∗
        a.abs' ↦* ws ∗ ownSliceCap w64 a.abs' (DFrac.own 1) ∗
        operand dx b.abs' xs ∗ operand dy c.abs' ys ∗
        (q ↦{fq} b -∗ r ↦{fr} c -∗
          p ↦ a ∗ (operand dx b.abs' xs -∗ operand dy c.abs' ys -∗ R)) ∗
        ⌜sameInput dx a.abs' b.abs' ws xs ∧ sameInput dy a.abs' c.abs' ws ys ∧
          natNormalized xs ∧ natNormalized ys ∧
          x = (if b.neg' then -natValue xs else natValue xs) ∧
          y = (if c.neg' then -natValue ys else natValue ys)⌝)

theorem arithmetic_binary (p q r : Loc) (x y : Int) :
    (binaryInputs p q r x y : IProp GF) ⊢ arithmeticInputs p q r x y (keptInputs p q r x y) := by
  unfold arithmeticInputs
  iintro H
  icases open_binary p q r x y $$ H with
    ⟨%a, %b, %c, %ws, %xs, %ys, %dx, %dy, Hq, Hr, Hws, Hwc, Hx, Hy, Hclose,
      %ax, %ay, %nx, %ny, %hx, %hy, -⟩
  iexists a, b, c, ws, xs, ys, dx, dy, DFrac.own (1 : Qp).half, DFrac.own (1 : Qp).half
  iframe
  ipureintro; exact ⟨ax, ay, nx, ny, hx, hy⟩

theorem arithmetic_one (p r : Loc) (x : Int) (s : GoSlice) :
    (ownInt p x ∗ r ↦□ Int'.mk false s ∗ s ↦*□ [W64 1] : IProp GF) ⊢
      arithmeticInputs p p r x 1 iprop(True) := by
  unfold ownInt arithmeticInputs
  iintro ⟨⟨%a, %ws, Hp, Hw, Hwc, %hx⟩, Hr, Hs⟩
  iexists a, a, Int'.mk false s, ws, ws, [W64 1], none, some DFrac.discard, DFrac.own 1, DFrac.discard
  simp only [operand]
  iframe Hp Hr Hw Hwc Hs
  isplitl
  · iintro Hp Hr
    iframe Hp
    iintro _ _
    ipureintro; trivial
  ipureintro
  exact ⟨by simp [sameInput], by simp [sameInput], hx.2.1, by simp [natNormalized], hx.1, rfl⟩

end Perennial.math.big
