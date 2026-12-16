/- Correction from Go's truncated division to Euclidean division. -/
module

public import Perennial.Proof.math.big.QuotientRemainder
public import Perennial.Proof.math.big.SignedWords

@[expose] public section

noncomputable section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

theorem euclidean_adjust (x y : Int) (hy : y ≠ 0) :
    (x.tmod y < 0 →
      (y < 0 → x.tdiv y + 1 = x / y ∧ x.tmod y - y = x % y) ∧
      (¬y < 0 → x.tdiv y - 1 = x / y ∧ x.tmod y + y = x % y)) ∧
    (¬x.tmod y < 0 → x.tdiv y = x / y ∧ x.tmod y = x % y) := by
  have lo := Int.emod_nonneg x hy
  have hi := Int.emod_lt x hy
  rw [Int.tdiv_eq_ediv, Int.tmod_eq_emod]
  split
  · simp; omega
  constructor
  · intro _
    constructor
    · intro h
      rw [Int.sign_eq_neg_one_of_neg h]; omega
    intro h
    rw [Int.sign_eq_one_of_pos (by omega)]; omega
  omega

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

theorem ownInt_ne (p q : Loc) (x y : Int) :
    (ownInt p x ∗ ownInt q y : IProp GF) ⊢ ⌜p ≠ q⌝ := by
  iintro ⟨Hp, Hq⟩
  ihave Hp := signed_of_own p x $$ Hp
  ihave Hq := signed_of_own q y $$ Hq
  iapply signedInt_ne p q x y $$ [$Hp $Hq]

theorem ownInt_zero (p : Loc) :
    (p ↦ zero_val Int' : IProp GF) ⊢ ownInt p 0 := by
  iintro Hp
  unfold ownInt
  iexists zero_val Int', []
  iframe Hp
  isplitr
  · iapply ownSlice_nil
  isplitr
  · iapply ownSliceCap_nil
  ipureintro
  exact ⟨rfl, by simp [natNormalized], fun _ => rfl⟩



theorem fresh_division (p t q r : Loc) (x y : Int) :
    (binaryInputs p q r x y ∗ ownInt t 0 : IProp GF) ⊢
    divisionInputs p t q r x y ∗ ⌜t ≠ p ∧ t ≠ q ∧ t ≠ r⌝ := by
  unfold binaryInputs divisionInputs divisionSource
  iintro ⟨⟨Hq, Hr, Hp⟩, Ht⟩
  ihave %tq := ownInt_ne t q _ _ $$ [$Ht $Hq]
  by_cases h : q = r
  · subst r
    simp only [↓reduceIte, or_self]
    icases Hr with %he
    subst y
    by_cases k : p = q
    · subst p
      simp only [↓reduceIte]
      isplitl
      · iexists x, 0
        iframe
        ipureintro; rfl
      ipureintro; exact ⟨tq, tq, tq⟩
    simp only [k, Ne.symm k, Ne.symm tq, ↓reduceIte]
    icases Hp with ⟨%z, Hp⟩
    ihave %tp := ownInt_ne t p _ _ $$ [$Ht $Hp]
    isplitl
    · iexists z, 0
      iframe
    ipureintro; exact ⟨tp, tq, tq⟩
  simp only [h, ↓reduceIte]
  ihave %tr := ownInt_ne t r _ _ $$ [$Ht $Hr]
  by_cases k : p = q
  · subst p
    simp only [Ne.symm h, Ne.symm tr, ↓reduceIte, _root_.true_or]
    isplitl
    · iexists x, 0
      iframe
      ipureintro; rfl
    ipureintro; exact ⟨tq, tq, tr⟩
  simp only [k, Ne.symm k, Ne.symm tq, ↓reduceIte, _root_.false_or]
  by_cases j : p = r
  · subst p
    simp only [↓reduceIte]
    isplitl
    · iexists y, 0
      iframe
      ipureintro; rfl
    ipureintro; exact ⟨tr, tq, tr⟩
  simp only [j, Ne.symm j, Ne.symm tr, ↓reduceIte]
  icases Hp with ⟨%z, Hp⟩
  ihave %tp := ownInt_ne t p _ _ $$ [$Ht $Hp]
  isplitl
  · iexists z, 0
    iframe
  ipureintro; exact ⟨tp, tq, tr⟩

theorem fresh_kept (p t q r : Loc) (x y : Int) (tq : t ≠ q) (tr : t ≠ r) :
    (divisionKept p t q r x y : IProp GF) ⊢ keptInputs p q r x y := by
  unfold divisionKept keptInputs
  simp only [Ne.symm tq, Ne.symm tr, _root_.or_false, eq_comm (a := p),
    or_comm (a := q = r)]
  iintro H; iexact H


theorem read_int (p : Loc) (x : Int) (dq : DFrac := .own 1) :
    (ownInt p x dq : IProp GF) ⊢ ∃ a : Int', p ↦{dq} a ∗ (p ↦{dq} a -∗ ownInt p x dq) ∗ ⌜a.neg' = decide (x < 0)⌝ := by
  unfold ownInt
  iintro ⟨%a, %ws, Hp, Hw, Hc, %hx⟩
  iexists a
  iframe Hp
  isplitl
  · iintro Hp
    iexists a, ws
    iframe
    ipureintro; exact hx
  ipureintro
  apply negative_iff _ _ _ hx.1
  intro hn
  exact natValue_pos _ (fun h => by have := hx.2.2 h; simp [hn] at this) hx.2.1

theorem read_divisor (p q r : Loc) (x y : Int) :
    (binaryInputs p q r x y : IProp GF) ⊢
    ∃ c : Int', r ↦ c ∗ (r ↦ c -∗ binaryInputs p q r x y) ∗ ⌜c.neg' = decide (y < 0)⌝ := by
  unfold binaryInputs
  iintro ⟨Hq, Hr, Hp⟩
  by_cases h : q = r
  · subst r
    simp only [↓reduceIte]
    icases Hr with %he
    subst y
    icases read_int q x $$ Hq with ⟨%b, Hq, Hret, %hb⟩
    iexists b
    iframe Hq
    isplitl
    · iintro Hq
      ihave Hq := Hret $$ Hq
      iframe Hq Hp
      ipureintro; rfl
    ipureintro; exact hb
  simp only [ite_eq_right h]
  icases read_int r y $$ Hr with ⟨%c, Hr, Hret, %hc⟩
  iexists c
  iframe Hr
  isplitl
  · iintro Hr
    ihave Hr := Hret $$ Hr
    iframe
  ipureintro; exact hc

theorem swap_division (p t q r : Loc) (x y : Int) (tq : t ≠ q) (tr : t ≠ r) :
    (divisionInputs p t q r x y : IProp GF) ⊢ divisionInputs t p q r x y := by
  unfold divisionInputs divisionSource
  simp only [Ne.symm tq, Ne.symm tr, ↓reduceIte]
  iintro ⟨%u, %v, Hp, Ht, Hq, Hr⟩
  iexists v, u
  iframe Ht Hp Hq Hr

theorem swap_kept (p t q r : Loc) (x y : Int) :
    (divisionKept t p q r x y : IProp GF) ⊢ divisionKept p t q r x y := by
  unfold divisionKept
  simp only [or_comm (a := q = t) (b := q = p), or_comm (a := r = t) (b := r = p)]
  iintro H; iexact H


end Perennial.math.big
