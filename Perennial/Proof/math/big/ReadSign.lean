/- Borrowing the original input signs after updating a receiver's magnitude. -/
module

public import Perennial.Proof.math.big.Binary

@[expose] public section

noncomputable section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

theorem negative_iff (b : Bool) (ws : List w64) (x : Int)
    (hx : x = if b then -natValue ws else natValue ws)
    (hp : b = true → 0 < natValue ws) : b = decide (x < 0) := by
  have := natValue_nonneg ws
  cases b
  · rw [decide_eq_false (by simp at hx; omega)]
  have := hp rfl
  rw [decide_eq_true (by simp at hx; omega)]

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

theorem borrow_sign (p q : Loc) (a : Int') (x : Int)
    (he : p = q → a.neg' = decide (x < 0)) :
    (p ↦{DFrac.own (1 : Qp).half} a ∗
      (if p = q then iprop(True) else ownInt q x) : IProp GF) ⊢
    ∃ b : Int', ⌜b.neg' = decide (x < 0)⌝ ∗ q ↦{DFrac.own (1 : Qp).half} b ∗
      (q ↦{DFrac.own (1 : Qp).half} b -∗ p ↦{DFrac.own (1 : Qp).half} a ∗
        (if p = q then iprop(True) else ownInt q x)) := by
  by_cases h : p = q
  · subst p
    simp only [↓reduceIte]
    iintro ⟨Hp, H⟩
    iexists a
    iframe Hp
    isplitr
    · ipureintro; exact he rfl
    iintro Hp
    iframe
  simp only [ite_eq_right h, ownInt]
  iintro ⟨Hp, %b, %ws, Hq, Hw, Hc, %hx⟩
  icases (typedPointsto_half_split q b 1).1 $$ Hq with ⟨Hq, Hq'⟩
  iexists b
  iframe Hq
  isplitr
  · ipureintro
    apply negative_iff _ _ _ hx.1
    intro hn
    exact natValue_pos _ (fun e => by have := hx.2.2 e; simp [hn] at this) hx.2.1
  iintro Hq
  ihave Hq := (typedPointsto_half_split q b 1).2 $$ [$Hq $Hq']
  iframe Hp
  iexists b, ws
  iframe
  ipureintro; exact hx

theorem borrow_signs (p q r : Loc) (a : Int') (x y : Int)
    (hx : p = q → a.neg' = decide (x < 0)) (hy : p = r → a.neg' = decide (y < 0))
    (he : q = r → x = y) :
    (p ↦ a ∗ keptInputs p q r x y : IProp GF) ⊢
    ∃ (b c : Int') (dq : Qp), ⌜b.neg' = decide (x < 0) ∧ c.neg' = decide (y < 0)⌝ ∗
      q ↦{DFrac.own dq} b ∗ r ↦{DFrac.own dq} c ∗
      (q ↦{DFrac.own dq} b -∗ r ↦{DFrac.own dq} c -∗ p ↦ a ∗ keptInputs p q r x y) := by
  unfold keptInputs
  iintro ⟨Hp, Hq, Hr⟩
  icases (typedPointsto_half_split p a 1).1 $$ Hp with ⟨Hp, Hp'⟩
  icases borrow_sign p q a x hx $$ [$Hp $Hq] with ⟨%b, %hb, Hq, Hx⟩
  by_cases h : q = r
  · subst r
    specialize he rfl
    subst y
    icases (typedPointsto_half_split q b (1 : Qp).half).1 $$ Hq with ⟨Hq, Hr'⟩
    iexists b, b, (1 : Qp).half.half
    iframe Hq Hr'
    isplitr
    · ipureintro; exact ⟨hb, hb⟩
    iintro Hq Hr'
    ihave Hq := (typedPointsto_half_split q b (1 : Qp).half).2 $$ [$Hq $Hr']
    icases Hx $$ Hq with ⟨Hp, Hq⟩
    ihave Hp := (typedPointsto_half_split p a 1).2 $$ [$Hp $Hp']
    iframe
  simp only [h, _root_.or_false]
  icases borrow_sign p r a y hy $$ [$Hp' $Hr] with ⟨%c, %hc, Hr, Hy⟩
  iexists b, c, (1 : Qp).half
  iframe Hq Hr
  isplitr
  · ipureintro; exact ⟨hb, hc⟩
  iintro Hq Hr
  icases Hx $$ Hq with ⟨Hp, Hq⟩
  icases Hy $$ Hr with ⟨Hp', Hr⟩
  ihave Hp := (typedPointsto_half_split p a 1).2 $$ [$Hp $Hp']
  iframe

end Perennial.math.big
