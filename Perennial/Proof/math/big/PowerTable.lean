/- The fixed four-bit table of Montgomery powers. -/
module

public import Perennial.Proof.math.big.MontgomeryInverse

@[expose] public section

noncomputable section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

def slots (p : Loc) (i : Nat) : IProp GF :=
  arrayElems (arrayIndexRef GoSlice (i : Int) p) (List.replicate (16-i) slice.nil) (DFrac.own 1)

theorem slots_start (p : Loc) :
    (p ↦ zero_val (GoArray GoSlice 16) : IProp GF) ⊢ slots p 0 := by
  iintro H
  ihave H := typedPointsto_split _ _ _ $$ H
  simp only [TypedPointsto.typedPointstoDef]
  icases H with ⟨-, H⟩
  unfold slots
  rw [Int.natCast_zero, go.arrayIndexRef_0]
  rw [show (zero_val (GoArray GoSlice 16)).arr = List.replicate (16-0) slice.nil by rfl]
  iexact H

theorem slots_next (p : Loc) (i : Nat) (h : i < 16) :
    (slots p i : IProp GF) ⊢ arrayIndexRef GoSlice (i : Int) p ↦ slice.nil ∗ slots p (i+1) := by
  unfold slots
  rw [show 16-i = (16-(i+1))+1 by omega, List.replicate_succ]
  iintro H
  icases (arrayElems_cons _ _ _ _).1 $$ H with ⟨He, H⟩
  rw [go.arrayIndexRef_0, ← go.arrayIndexRef_add, show (i : Int) + 1 = ↑(i+1) by omega]
  iframe

abbrev powers (p : Loc) (i : Nat) (m x : Int) (n : w64) : IProp GF :=
  iprop(□ ∀ j : Nat, ⌜j < i⌝ -∗ ∃ (s : GoSlice) (ws : List w64),
    arrayIndexRef GoSlice (j : Int) p ↦□ s ∗ s ↦*□ ws ∗
      ⌜s.len = n ∧ MontRep m (sint.nat n) (x^j) (natValue ws)⌝)

theorem powers_extend (p : Loc) (i : Nat) (m x : Int) (n : w64) (s : GoSlice) (ws : List w64)
    (h : s.len = n) (hv : MontRep m (sint.nat n) (x^i) (natValue ws)) :
    (powers p i m x n ∗ arrayIndexRef GoSlice (i : Int) p ↦□ s ∗ s ↦*□ ws : IProp GF) ⊢
      powers p (i+1) m x n := by
  unfold powers
  iintro ⟨#H, #He, #Hw⟩
  imodintro
  iintro %j %hj
  by_cases he : j = i
  · subst j
    iexists s, ws
    iframe He Hw
    ipureintro; exact ⟨h, hv⟩
  iapply H
  ipureintro; omega


theorem powers_get (p : Loc) (i : Nat) (m x : Int) (n : w64) (j : Nat) (hj : j < i) :
    (powers p i m x n : IProp GF) ⊢ ∃ (s : GoSlice) (ws : List w64),
      arrayIndexRef GoSlice (j : Int) p ↦□ s ∗ s ↦*□ ws ∗
        ⌜s.len = n ∧ MontRep m (sint.nat n) (x^j) (natValue ws)⌝ := by
  unfold powers
  iintro #H
  iapply H
  ipureintro; exact hj

end Perennial.math.big
