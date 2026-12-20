/- Read shares for signed division, with either destination available as an input. -/
module

public import Perennial.Proof.math.big.DivisionInputs

@[expose] public section

noncomputable section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- Own both destinations fully. Inputs may borrow either destination,
or supply independent read shares (including two shares of one input). -/
def pairInputs (p t q r : Loc) (z w x y : Int) (d e : DFrac) : IProp GF :=
  iprop(ownInt p z ∗ ownInt t w ∗ divisionSource p t q z w x d ∗ divisionSource p t r z w y e)

def pairKept (p t q r : Loc) (x y : Int) (d e : DFrac) : IProp GF :=
  iprop((if q = p ∨ q = t then iprop(True) else ownInt q x d) ∗
        (if r = p ∨ r = t then iprop(True) else ownInt r y e))

abbrev fracDivision (name : GoString) (op : Int → Int → Int) : Prop :=
  ∀ (p q r : Loc) (z x y : Int) (d e : DFrac), y ≠ 0 →
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ fracInputs p q r z x y d e }}
      (App (App (Val (p @!! go.GoType.PointerType Int'.ty @!! name)) (Val #q)) (Val #r))
    {{ RET #p; ownInt p (op x y) ∗ fracKept p q r x y d e }}

/-- Treat a single destination as both possible sources of an aliased input.
The same header can be read again after the magnitude has been updated. -/
theorem single_view (p q : Loc) (a : Int') (ws : List w64) (z x : Int) (d : DFrac)
    (hz : represents a ws z) :
    (if p = q then iprop(⌜z = x⌝) else ownInt q x d : IProp GF) ⊢
    ∃ (b : Int') (xs : List w64) (f : Option DFrac),
      ⌜headerAlias f p p q a a b ∧ sameInput f a.abs' b.abs' ws xs ∧ represents b xs x⌝ ∗
      sourceHeader f q b ∗ operand f b.abs' xs ∗
      (sourceHeader f q b -∗ operand f b.abs' xs -∗ (if p = q then iprop(True) else ownInt q x d)) := by
  have view := source_views (GF := GF) p p q a a ws ws z z x d hz hz
  have eq : divisionSource (GF := GF) p p q z z x d =
      (if p = q then iprop(⌜z = x⌝) else ownInt q x d) := by
    by_cases h : p = q <;> simp [divisionSource, h, eq_comm]
  simp only [eq, _root_.or_self, eq_comm (a := q) (b := p)] at view
  iintro H
  icases view $$ H with ⟨%b, %xs, %f, ⟨%hb, %ha, %hx⟩, Hq, Hx, Hq', Hx', Hclose⟩
  iexists b, xs, f
  iframe Hq Hx
  isplitr
  · ipureintro; exact ⟨hb, fun h => (ha h).elim id id, hx⟩
  iintro Hq Hx
  iapply Hclose $$ Hq Hx Hq' Hx'

theorem open_pair (p t q r : Loc) (z w x y : Int) (d f : DFrac) :
    (pairInputs p t q r z w x y d f : IProp GF) ⊢
    divisionReady p t q r x y (pairKept p t q r x y d f) := by
  unfold pairInputs pairKept divisionReady
  iintro ⟨Hp, Ht, Hq, Hr⟩
  iunfold ownInt at Hp Ht
  icases Hp with ⟨%a, %ws, Hp, Hw, Hwc, %hu⟩
  icases Ht with ⟨%e, %vs, Ht, Hv, Hvc, %hv⟩
  icases source_views p t q a e ws vs z w x d hu hv $$ Hq with
    ⟨%b, %xs, %dx, %hx, Hq, Hx, Hq', Hx', Hback⟩
  icases source_views p t r a e ws vs z w y f hu hv $$ Hr with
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
private theorem borrow_single (p q : Loc) (a b : Int') (d : Option DFrac)
    (h : headerAlias d p p q a a b) :
    (p ↦{DFrac.own (1 : Qp).half.half} a ∗ sourceHeader d q b : IProp GF) ⊢
    q ↦{d.getD (.own (1 : Qp).half.half)} b ∗
      (q ↦{d.getD (.own (1 : Qp).half.half)} b -∗
        p ↦{DFrac.own (1 : Qp).half.half} a ∗ sourceHeader d q b) := by
  iintro ⟨Hp, Hq⟩
  cases d with
  | none =>
    obtain ⟨rfl, rfl⟩ := (h rfl).elim id id
    simp only [Option.getD]
    iframe Hp; iintro Hp; iframe
  | some f =>
    simp only [sourceHeader, Option.getD]
    iframe Hq; iintro Hq; iframe

omit [GooseSemantics] in
/-- Quo and Rem have only one destination. Keep half its header and
lend one quarter to each argument that aliases it. -/
theorem borrow_single_headers (p q r : Loc) (a b c : Int') (dx dy : Option DFrac)
    (hx : headerAlias dx p p q a a b) (hy : headerAlias dy p p r a a c) :
    (p ↦ a ∗ sourceHeader dx q b ∗ sourceHeader dy r c : IProp GF) ⊢
    p ↦{DFrac.own (1 : Qp).half} a ∗ q ↦{dx.getD (.own (1 : Qp).half.half)} b ∗
    r ↦{dy.getD (.own (1 : Qp).half.half)} c ∗
    (p ↦{DFrac.own (1 : Qp).half} a -∗ q ↦{dx.getD (.own (1 : Qp).half.half)} b -∗
      r ↦{dy.getD (.own (1 : Qp).half.half)} c -∗
      p ↦ a ∗ sourceHeader dx q b ∗ sourceHeader dy r c) := by
  iintro ⟨Hp, Hq, Hr⟩
  icases (typedPointsto_half_split p a 1).1 $$ Hp with ⟨Hp, Hp'⟩
  icases (typedPointsto_half_split p a (1 : Qp).half).1 $$ Hp' with ⟨H1, H2⟩
  icases borrow_single p q a b dx hx $$ [$H1 $Hq] with ⟨Hq, Hx⟩
  icases borrow_single p r a c dy hy $$ [$H2 $Hr] with ⟨Hr, Hy⟩
  iframe Hp Hq Hr
  iintro Hp Hq Hr
  icases Hx $$ Hq with ⟨H1, Hq⟩
  icases Hy $$ Hr with ⟨H2, Hr⟩
  ihave Hp' := (typedPointsto_half_split p a (1 : Qp).half).2 $$ [$H1 $H2]
  ihave Hp := (typedPointsto_half_split p a 1).2 $$ [$Hp $Hp']
  iframe

/-- The legacy contract supplies each distinct integer once. Split a
repeated, separate input and return both shares to its owner. -/
theorem share_binary (p q r : Loc) (x y : Int) :
    (binaryInputs p q r x y : IProp GF) ⊢ ∃ (z : Int) (d e : DFrac),
      fracInputs p q r z x y d e ∗ (fracKept p q r x y d e -∗ keptInputs p q r x y) := by
  unfold binaryInputs keptInputs fracInputs fracKept
  by_cases h : p = q
  · subst q
    iintro H
    iexists x, DFrac.own 1, DFrac.own 1
    by_cases k : p = r
    · subst r
      simp
      icases H with ⟨Hp, %he, -⟩; subst y
      iframe; isplitr; · isplit <;> itrivial
      iintro H; iexact H
    simp [k]
    icases H with ⟨Hp, Hr, -⟩; iframe; iintro H; iexact H
  by_cases k : p = r
  · subst r
    iintro H
    iexists y, DFrac.own 1, DFrac.own 1
    simp [h, Ne.symm h]
    icases H with ⟨Hq, Hp, -⟩; iframe; iintro H; iexact H
  simp [h, k]
  iintro ⟨Hq, Hr, %z, Hp⟩
  by_cases j : q = r
  · subst r
    simp
    icases Hr with %he; subst y
    iexists z, DFrac.own (1 : Qp).half, DFrac.own (1 : Qp).half
    iframe Hp
    isplitl
    · iapply (ownInt_half _ _).1 $$ Hq
    iintro H
    ihave Hq := (ownInt_half _ _).2 $$ H
    iframe
  simp [j]
  iexists z, DFrac.own 1, DFrac.own 1
  iframe; iintro H; iexact H

end Perennial.math.big
