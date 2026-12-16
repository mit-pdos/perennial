/-
Two-input operations on big.Int. A receiver may replace either input, and
the two arguments may be the same integer.
-/
module

public import Perennial.Proof.math.big.Operand

@[expose] public section

noncomputable section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- Own each distinct integer once. The old receiver value is irrelevant
when it is separate from both inputs. -/
def binaryInputs (p q r : Loc) (x y : Int) (d : DFrac := .own 1) (e : DFrac := .own 1) : IProp GF :=
  iprop(ownInt q x d ∗ (if q = r then iprop(⌜x = y⌝) else ownInt r y e) ∗
    (if p = q ∨ p = r then iprop(True) else iprop(∃ z, ownInt p z)))

/-- Separate inputs survive the update. -/
def keptInputs (p q r : Loc) (x y : Int) (d : DFrac := .own 1) (e : DFrac := .own 1) : IProp GF :=
  iprop((if p = q then iprop(True) else ownInt q x d) ∗
    (if p = r ∨ q = r then iprop(True) else ownInt r y e))

theorem half_words (s : GoSlice) (ws : List w64) :
    (s ↦* ws : IProp GF) ⊣⊢
      s ↦*{DFrac.own (1 : Qp).half} ws ∗ s ↦*{DFrac.own (1 : Qp).half} ws := by
  rw [dfrac_own_half_half 1]
  exact (ownSlice_dfractional _ _).dfractional _ _

/-- Borrow the receiver's words for a read-only comparison before writing. -/
theorem read_operand (s x : GoSlice) (ws xs : List w64) (d : Option DFrac)
    (ha : sameInput d s x ws xs) :
    (s ↦*{DFrac.own (1 : Qp).half} ws ∗ operand d x xs : IProp GF) ⊢
      x ↦*{d.getD (DFrac.own (1 : Qp).half)} xs ∗
        (x ↦*{d.getD (DFrac.own (1 : Qp).half)} xs -∗
          s ↦*{DFrac.own (1 : Qp).half} ws ∗ operand d x xs) := by
  cases d with
  | none =>
    obtain ⟨rfl, rfl⟩ := ha rfl
    simp only [operand, Option.getD]
    iintro ⟨Hs, Hx⟩
    iframe Hs
    iintro Hs
    iframe
  | some dq =>
    simp only [operand, Option.getD]
    iintro ⟨Hs, Hx⟩
    iframe Hx
    iintro Hx
    iframe


/-- Give each argument a readable struct while the method evaluates its
arguments. Return both reads to obtain the writable receiver. -/
theorem open_binary_headers (p q r : Loc) (x y : Int) :
    (binaryInputs p q r x y : IProp GF) ⊢
      ∃ (a b c : Int') (ws xs ys : List w64) (dx dy : Option DFrac),
        q ↦{DFrac.own (1 : Qp).half} b ∗ r ↦{DFrac.own (1 : Qp).half} c ∗
        a.abs' ↦* ws ∗ ownSliceCap w64 a.abs' (DFrac.own 1) ∗
        operand dx b.abs' xs ∗ operand dy c.abs' ys ∗
        (if p = q ∨ p = r then iprop(True) else iprop(p ↦ a)) ∗
        ((if p = q ∨ p = r then iprop(True) else iprop(p ↦ a)) -∗
          q ↦{DFrac.own (1 : Qp).half} b -∗ r ↦{DFrac.own (1 : Qp).half} c -∗
          p ↦ a ∗ (operand dx b.abs' xs -∗ operand dy c.abs' ys -∗ keptInputs p q r x y)) ∗
        ⌜sameInput dx a.abs' b.abs' ws xs ∧ sameInput dy a.abs' c.abs' ws ys ∧
          natNormalized xs ∧ natNormalized ys ∧
          x = (if b.neg' then -natValue xs else natValue xs) ∧
          y = (if c.neg' then -natValue ys else natValue ys) ∧
          (b.neg' = true → 0 < natValue xs) ∧ (c.neg' = true → 0 < natValue ys) ∧
          (p = q → a = b) ∧ (p = r → a = c) ∧ (q = r → x = y)⌝ := by
  unfold binaryInputs keptInputs ownInt
  iintro ⟨⟨%b, %xs, Hq, Hxs, Hxc, %hx⟩, Hr, Hp⟩
  have px : b.neg' = true → 0 < natValue xs := fun h =>
    natValue_pos xs (fun he => by have := hx.2.2 he; simp [h] at this) hx.2.1
  by_cases hqr : q = r
  · subst r
    simp only [↓reduceIte, or_self, or_true]
    icases Hr with %he
    subst y
    icases (typedPointsto_half_split q b 1).1 $$ Hq with ⟨Hq, Hr⟩
    by_cases hpq : p = q
    · subst p
      simp only [↓reduceIte]
      iexists b, b, b, xs, xs, xs, none, none
      simp only [operand]
      iframe
      isplitl
      · iintro Hrecv Hq Hr
        ihave Hp := (typedPointsto_half_split q b 1).2 $$ [$Hq $Hr]
        iframe
        iintro _ _
        ipureintro
        trivial
      ipureintro
      simp [sameInput, hx]; exact px
    simp only [ite_eq_right hpq]
    icases Hp with ⟨%z, %a, %ws, Hp, Hws, Hwc, -⟩
    icases (half_words _ _).1 $$ Hxs with ⟨Hxs, Hys⟩
    iexists a, b, b, ws, xs, xs, some (DFrac.own (1 : Qp).half), some (DFrac.own (1 : Qp).half)
    simp only [operand]
    iframe Hq Hr Hws Hwc Hxs Hys Hp
    isplitl
    · iintro Hrecv Hq Hr
      iframe Hrecv
      iintro Hxs Hys
      ihave Hq := (typedPointsto_half_split q b 1).2 $$ [$Hq $Hr]
      ihave Hxs := (half_words _ _).2 $$ [$Hxs $Hys]
      isplitl
      · iexists b, xs
        iframe
        ipureintro
        exact hx
      ipureintro; trivial
    ipureintro
    simp [sameInput, hx, hpq]; exact px
  simp only [hqr, ↓reduceIte, _root_.or_false]
  icases Hr with ⟨%c, %ys, Hr, Hys, Hyc, %hy⟩
  have py : c.neg' = true → 0 < natValue ys := fun h =>
    natValue_pos ys (fun he => by have := hy.2.2 he; simp [h] at this) hy.2.1
  icases (typedPointsto_half_split q b 1).1 $$ Hq with ⟨Hq, Hq'⟩
  icases (typedPointsto_half_split r c 1).1 $$ Hr with ⟨Hr, Hr'⟩
  by_cases hpq : p = q
  · subst p
    simp only [hqr, ↓reduceIte, _root_.true_or]
    iexists b, b, c, xs, xs, ys, none, some (DFrac.own 1)
    simp only [operand]
    iframe Hq Hr Hxs Hxc Hys
    isplitr
    · ipureintro; trivial
    isplitl
    · iintro Hrecv Hq Hr
      ihave Hp := (typedPointsto_half_split q b 1).2 $$ [$Hq $Hq']
      ihave Hr := (typedPointsto_half_split r c 1).2 $$ [$Hr $Hr']
      iframe Hp
      iintro _ Hys
      isplitr
      · ipureintro; trivial
      iexists c, ys
      iframe
      ipureintro
      exact hy
    ipureintro
    simp [sameInput, hx, hy]; exact ⟨px, py⟩
  simp only [hpq, ↓reduceIte, _root_.false_or]
  by_cases hpr : p = r
  · subst p
    simp only [↓reduceIte]
    iexists c, b, c, ys, xs, ys, some (DFrac.own 1), none
    simp only [operand]
    iframe Hq Hr Hys Hyc Hxs
    isplitr
    · ipureintro; trivial
    isplitr
    · ipureintro; trivial
    isplitl
    · iintro Hrecv Hq Hr
      ihave Hq := (typedPointsto_half_split q b 1).2 $$ [$Hq $Hq']
      ihave Hp := (typedPointsto_half_split r c 1).2 $$ [$Hr $Hr']
      iframe Hp
      iintro Hxs _
      isplitl
      · iexists b, xs
        iframe
        ipureintro
        exact hx
      ipureintro
      trivial
    ipureintro
    simp [sameInput, hx, hy]; exact ⟨px, py⟩
  simp only [ite_eq_right hpr]
  icases Hp with ⟨%z, %a, %ws, Hp, Hws, Hwc, -⟩
  iexists a, b, c, ws, xs, ys, some (DFrac.own 1), some (DFrac.own 1)
  simp only [operand]
  iframe Hq Hr Hws Hwc Hxs Hys Hp
  isplitl
  · iintro Hrecv Hq Hr
    ihave Hq := (typedPointsto_half_split q b 1).2 $$ [$Hq $Hq']
    ihave Hr := (typedPointsto_half_split r c 1).2 $$ [$Hr $Hr']
    iframe Hrecv
    iintro Hxs Hys
    isplitl [Hq Hxs Hxc]
    · iexists b, xs
      iframe
      ipureintro
      exact hx
    iexists c, ys
    iframe
    ipureintro
    exact hy
  ipureintro
  simp [sameInput, hx, hy, hpr]; exact ⟨px, py⟩

theorem open_binary (p q r : Loc) (x y : Int) :
    (binaryInputs p q r x y : IProp GF) ⊢
      ∃ (a b c : Int') (ws xs ys : List w64) (dx dy : Option DFrac),
        q ↦{DFrac.own (1 : Qp).half} b ∗ r ↦{DFrac.own (1 : Qp).half} c ∗
        a.abs' ↦* ws ∗ ownSliceCap w64 a.abs' (DFrac.own 1) ∗
        operand dx b.abs' xs ∗ operand dy c.abs' ys ∗
        (q ↦{DFrac.own (1 : Qp).half} b -∗ r ↦{DFrac.own (1 : Qp).half} c -∗
          p ↦ a ∗ (operand dx b.abs' xs -∗ operand dy c.abs' ys -∗ keptInputs p q r x y)) ∗
        ⌜sameInput dx a.abs' b.abs' ws xs ∧ sameInput dy a.abs' c.abs' ws ys ∧
          natNormalized xs ∧ natNormalized ys ∧
          x = (if b.neg' then -natValue xs else natValue xs) ∧
          y = (if c.neg' then -natValue ys else natValue ys) ∧
          (b.neg' = true → 0 < natValue xs) ∧ (c.neg' = true → 0 < natValue ys) ∧
          (p = q → a = b) ∧ (p = r → a = c) ∧ (q = r → x = y)⌝ := by
  iintro H
  icases open_binary_headers p q r x y $$ H with
    ⟨%a, %b, %c, %ws, %xs, %ys, %dx, %dy, Hq, Hr, Hws, Hwc, Hx, Hy, Hp, Hclose, %h⟩
  iexists a, b, c, ws, xs, ys, dx, dy
  iframe Hq Hr Hws Hwc Hx Hy
  isplitl
  · iintro Hq Hr
    iapply Hclose $$ Hp Hq Hr
  ipureintro; exact h

end Perennial.math.big
