/-
Usage of `typedPointsto_valid_2` (`Golang/Theory/Unsafe.lean`): a `uint64` cell owned whole is
no cell's read-only points-to (the shape of a fresh object's field, owned until it is
published, against the persistently readable fields of the published ones), and the fractions of
two points-tos of a `uint32` cell compose.
-/
module

public import Perennial.Golang.Theory.Unsafe

@[expose] public section

namespace Perennial
namespace TypedPointstoValidTest

open Iris Iris.BI

section
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [GoSemanticsFunctions] [go.PreSemantics]

theorem w64_own_discard_false (l : Loc) (v w : w64) :
    typedPointsto (GF := GF) l v (DFrac.own 1) ∗ typedPointsto l w DFrac.discard ⊢ False :=
  typedPointsto_own_discard_false (by decide) l v w

/-- A fresh cell `l` owned whole differs from every published (read-only) cell `l'`. -/
theorem w64_fresh_ne (l l' : Loc) (v w : w64) :
    ⊢ typedPointsto (GF := GF) l v (DFrac.own 1) -∗ typedPointsto l' w DFrac.discard -∗
      ⌜l ≠ l'⌝ := by
  iintro H1 H2
  by_cases h : l = l'
  · subst h
    iexfalso
    iapply w64_own_discard_false l v w
    isplitl [H1]
    · iexact H1
    · iexact H2
  · ipureintro; exact h

theorem w32_valid (l : Loc) (v w : w32) (dq1 dq2 : DFrac) :
    typedPointsto (GF := GF) l v dq1 ∗ typedPointsto l w dq2 ⊢ ⌜✓ (dq1 • dq2)⌝ :=
  typedPointsto_valid_2 (by decide) l v w _ _

/-- info: 'Perennial.TypedPointstoValidTest.w64_own_discard_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms w64_own_discard_false
/-- info: 'Perennial.TypedPointstoValidTest.w64_fresh_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms w64_fresh_ne

end

end TypedPointstoValidTest
end Perennial
