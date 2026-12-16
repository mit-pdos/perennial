/- Ownership for division with distinct quotient and remainder destinations. -/
module

public import Perennial.Proof.math.big.DivisionAlias
public import Perennial.Proof.math.big.Fractional

@[expose] public section

noncomputable section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

def represents [GooseExts] (a : Int') (ws : List w64) (x : Int) : Prop :=
  (x = if a.neg' then -natValue ws else natValue ws) ∧ natNormalized ws ∧
    (ws = [] → a.neg' = false)

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

def divisionSource (p t q : Loc) (u v x : Int) (dq : DFrac := .own 1) : IProp GF :=
  if q = p then iprop(⌜x = u⌝) else if q = t then iprop(⌜x = v⌝) else ownInt q x dq

def divisionInputs (p t q r : Loc) (x y : Int) : IProp GF :=
  iprop(∃ u v : Int, ownInt p u ∗ ownInt t v ∗ divisionSource p t q u v x ∗
    (if q = r then iprop(⌜x = y⌝) else divisionSource p t r u v y))

def divisionKept (p t q r : Loc) (x y : Int) : IProp GF :=
  iprop((if q = p ∨ q = t then iprop(True) else ownInt q x) ∗
    (if q = r ∨ r = p ∨ r = t then iprop(True) else ownInt r y))

/-- A separate operand supplies its header at the same share as its words.
An aliased operand borrows the header from its destination. -/
def sourceHeader (d : Option DFrac) (q : Loc) (b : Int') : IProp GF :=
  match d with
  | none => iprop(True)
  | some f => iprop(q ↦{f} b)

def headerAlias (d : Option DFrac) (p t q : Loc) (a e b : Int') : Prop :=
  d = none → (q = p ∧ b = a) ∨ (q = t ∧ b = e)

theorem source_views (p t q : Loc) (a e : Int') (ws vs : List w64) (u v x : Int) (dq : DFrac)
    (hu : represents a ws u) (hv : represents e vs v) :
    (divisionSource p t q u v x dq : IProp GF) ⊢
    ∃ (b : Int') (xs : List w64) (d : Option DFrac),
      ⌜headerAlias d p t q a e b ∧ divisionAlias d a.abs' e.abs' b.abs' ws vs xs ∧ represents b xs x⌝ ∗
      sourceHeader d q b ∗ operand d b.abs' xs ∗ sourceHeader d q b ∗ operand d b.abs' xs ∗
      (sourceHeader d q b -∗ operand d b.abs' xs -∗ sourceHeader d q b -∗ operand d b.abs' xs -∗
        (if q = p ∨ q = t then iprop(True) else ownInt q x dq)) := by
  unfold divisionSource
  by_cases h : q = p
  · subst q
    simp only [↓reduceIte, _root_.true_or]
    iintro %he
    subst x
    iexists a, ws, none
    simp only [sourceHeader, operand]
    isplitr
    · ipureintro; exact ⟨fun _ => Or.inl ⟨rfl, rfl⟩, fun _ => Or.inl ⟨rfl, rfl⟩, hu⟩
    iterate 4 (isplitr; · ipureintro; trivial)
    iintro _ _ _ _; ipureintro; trivial
  by_cases k : q = t
  · simp only [h, ite_eq_left k, ↓reduceIte, _root_.false_or]
    iintro %he
    subst x
    iexists e, vs, none
    simp only [sourceHeader, operand]
    isplitr
    · ipureintro; exact ⟨fun _ => Or.inr ⟨k, rfl⟩, fun _ => Or.inr ⟨rfl, rfl⟩, hv⟩
    iterate 4 (isplitr; · ipureintro; trivial)
    iintro _ _ _ _; ipureintro; trivial
  simp only [h, k, ↓reduceIte, _root_.false_or, ownInt]
  iintro ⟨%b, %xs, Hq, Hx, Hc, %hx⟩
  obtain ⟨f, hf⟩ := split_share dq
  subst dq
  icases ((typedPointsto_dfractional q b).dfractional f f).1 $$ Hq with ⟨Hq, Hq'⟩
  icases ((ownSlice_dfractional _ _).dfractional f f).1 $$ Hx with ⟨Hx, Hx'⟩
  iexists b, xs, some f
  simp only [sourceHeader, operand]
  iframe Hq Hq' Hx Hx'
  isplitr
  · ipureintro; exact ⟨by simp [headerAlias], by simp [divisionAlias], hx⟩
  iintro Hq Hx Hq' Hx'
  ihave Hq := ((typedPointsto_dfractional q b).dfractional f f).2 $$ [$Hq $Hq']
  ihave Hx := ((ownSlice_dfractional _ _).dfractional f f).2 $$ [$Hx $Hx']
  iexists b, xs
  iframe
  ipureintro; exact hx

/-- Reusable output storage and readable input words. Scratch receivers
only supply storage. Their previous sign bits may be stale. -/
def divisionReady (p t q r : Loc) (x y : Int) (R : IProp GF) : IProp GF :=
  iprop(∃ (a e b c : Int') (ws vs xs ys : List w64) (dx dy : Option DFrac),
      p ↦ a ∗ t ↦ e ∗ sourceHeader dx q b ∗ sourceHeader dy r c ∗
      a.abs' ↦* ws ∗ ownSliceCap w64 a.abs' (DFrac.own 1) ∗
      e.abs' ↦* vs ∗ ownSliceCap w64 e.abs' (DFrac.own 1) ∗
      operand dx b.abs' xs ∗ operand dy c.abs' ys ∗
      (sourceHeader dx q b -∗ sourceHeader dy r c -∗ operand dx b.abs' xs -∗
        operand dy c.abs' ys -∗ R) ∗
      ⌜headerAlias dx p t q a e b ∧ divisionAlias dx a.abs' e.abs' b.abs' ws vs xs ∧ represents b xs x⌝ ∗
      ⌜headerAlias dy p t r a e c ∧ divisionAlias dy a.abs' e.abs' c.abs' ws vs ys ∧ represents c ys y⌝)

theorem open_division (p t q r : Loc) (x y : Int) :
    (divisionInputs p t q r x y : IProp GF) ⊢
    divisionReady p t q r x y (divisionKept p t q r x y) := by
  unfold divisionReady divisionInputs divisionKept
  iintro ⟨%u, %v, Hp, Ht, Hq, Hr⟩
  iunfold ownInt at Hp Ht
  icases Hp with ⟨%a, %ws, Hp, Hw, Hwc, %hu⟩
  icases Ht with ⟨%e, %vs, Ht, Hv, Hvc, %hv⟩
  icases source_views p t q a e ws vs u v x (.own 1) hu hv $$ Hq with
    ⟨%b, %xs, %dx, %hx, Hq, Hx, Hq', Hx', Hback⟩
  by_cases h : q = r
  · subst r
    simp only [↓reduceIte, _root_.true_or]
    icases Hr with %he
    subst y
    iexists a, e, b, b, ws, vs, xs, xs, dx, dx
    iframe Hp Ht Hq Hq' Hw Hwc Hv Hvc Hx Hx'
    isplitl
    · iintro Hq Hr Hx Hy
      ihave Hq := Hback $$ Hq Hx Hr Hy
      iframe
    isplitr <;> ipureintro <;> exact hx
  simp only [h, ↓reduceIte, _root_.false_or]
  icases source_views p t r a e ws vs u v y (.own 1) hu hv $$ Hr with
    ⟨%c, %ys, %dy, %hy, Hr, Hy, Hr', Hy', Hback'⟩
  iexists a, e, b, c, ws, vs, xs, ys, dx, dy
  iframe Hp Ht Hq Hr Hw Hwc Hv Hvc Hx Hy
  isplitl
  · iintro Hq Hr Hx Hy
    ihave Hq := Hback $$ Hq Hx Hq' Hx'
    ihave Hr := Hback' $$ Hr Hy Hr' Hy'
    iframe
  isplitr
  · ipureintro; exact hx
  ipureintro; exact hy

omit [GooseSemantics] in
private theorem borrow_header (p t q : Loc) (a e b : Int') (d : Option DFrac)
    (h : headerAlias d p t q a e b) :
    (p ↦{DFrac.own (1 : Qp).half.half} a ∗ t ↦{DFrac.own (1 : Qp).half.half} e ∗
      sourceHeader d q b : IProp GF) ⊢
    q ↦{d.getD (.own (1 : Qp).half.half)} b ∗
      (q ↦{d.getD (.own (1 : Qp).half.half)} b -∗ p ↦{DFrac.own (1 : Qp).half.half} a ∗
        t ↦{DFrac.own (1 : Qp).half.half} e ∗ sourceHeader d q b) := by
  iintro ⟨Hp, Ht, Hq⟩
  cases d with
  | none =>
    simp only [Option.getD]
    rcases h rfl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · iframe Hp
      iintro Hp
      iframe
    iframe Ht
    iintro Ht
    iframe
  | some dq =>
    simp only [sourceHeader, Option.getD]
    iframe Hq
    iintro Hq
    iframe

omit [GooseSemantics] in
theorem borrow_headers (p t q r : Loc) (a e b c : Int') (dx dy : Option DFrac)
    (hx : headerAlias dx p t q a e b) (hy : headerAlias dy p t r a e c) :
    (p ↦ a ∗ t ↦ e ∗ sourceHeader dx q b ∗ sourceHeader dy r c : IProp GF) ⊢
    p ↦{DFrac.own (1 : Qp).half} a ∗ t ↦{DFrac.own (1 : Qp).half} e ∗
    q ↦{dx.getD (.own (1 : Qp).half.half)} b ∗ r ↦{dy.getD (.own (1 : Qp).half.half)} c ∗
    (p ↦{DFrac.own (1 : Qp).half} a -∗ t ↦{DFrac.own (1 : Qp).half} e -∗
      q ↦{dx.getD (.own (1 : Qp).half.half)} b -∗ r ↦{dy.getD (.own (1 : Qp).half.half)} c -∗
      p ↦ a ∗ t ↦ e ∗ sourceHeader dx q b ∗ sourceHeader dy r c) := by
  iintro ⟨Hp, Ht, Hq, Hr⟩
  icases (typedPointsto_half_split p a 1).1 $$ Hp with ⟨Hp, Hp'⟩
  icases (typedPointsto_half_split t e 1).1 $$ Ht with ⟨Ht, Ht'⟩
  icases (typedPointsto_half_split p a (1 : Qp).half).1 $$ Hp' with ⟨Hp₁, Hp₂⟩
  icases (typedPointsto_half_split t e (1 : Qp).half).1 $$ Ht' with ⟨Ht₁, Ht₂⟩
  icases borrow_header p t q a e b dx hx $$ [$Hp₁ $Ht₁ $Hq] with ⟨Hq, Hx⟩
  icases borrow_header p t r a e c dy hy $$ [$Hp₂ $Ht₂ $Hr] with ⟨Hr, Hy⟩
  iframe Hp Ht Hq Hr
  iintro Hp Ht Hq Hr
  icases Hx $$ Hq with ⟨Hp₁, Ht₁, Hq⟩
  icases Hy $$ Hr with ⟨Hp₂, Ht₂, Hr⟩
  ihave Hp' := (typedPointsto_half_split p a (1 : Qp).half).2 $$ [$Hp₁ $Hp₂]
  ihave Ht' := (typedPointsto_half_split t e (1 : Qp).half).2 $$ [$Ht₁ $Ht₂]
  ihave Hp := (typedPointsto_half_split p a 1).2 $$ [$Hp $Hp']
  ihave Ht := (typedPointsto_half_split t e 1).2 $$ [$Ht $Ht']
  iframe

omit [GooseSemantics] in
theorem updated_header (p t q : Loc) (a e b : Int') (d : Option DFrac)
    (h : headerAlias d p t q a e b) (s u : GoSlice) :
    ∃ b' : Int', headerAlias d p t q {a with abs' := s} {e with abs' := u} b' ∧
      b'.neg' = b.neg' ∧ sourceHeader (GF := GF) (hG := hG) d q b = sourceHeader d q b' := by
  cases d with
  | none =>
    rcases h rfl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨_, fun _ => Or.inl ⟨rfl, rfl⟩, rfl, by simp only [sourceHeader]⟩
    exact ⟨_, fun _ => Or.inr ⟨rfl, rfl⟩, rfl, by simp only [sourceHeader]⟩
  | some dq => exact ⟨b, by simp [headerAlias], rfl, rfl⟩


end Perennial.math.big
