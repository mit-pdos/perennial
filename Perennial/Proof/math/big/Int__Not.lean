/-
The proof of `math/big.Int.Not`.
-/
module

public import Perennial.Spec.math.big.Int__Not
public import Perennial.Proof.math.big.Unary
public import Perennial.Spec.math.big.nat__add
public import Perennial.Spec.math.big.nat__sub

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : math.big.Assumptions]

theorem math.big.Int.Not.wp_proof
    (wp_add : math.big.nat.add.spec (GF := GF) (hG := hG))
    (wp_sub : math.big.nat.sub.spec (GF := GF) (hG := hG)) :
    math.big.Int.Not.spec (GF := GF) (hG := hG) := fun p q z x => by
  wp_start as ⟨Hq, Hp⟩
  icases natOne_of_init $$ Hpkg with ⟨%one, #Hone, #Hwords⟩
  have no : natNormalized [W64 1] := by unfold natNormalized; decide
  have vo : natValue [W64 1] = 1 := rfl
  iunfold ownInt at Hq
  icases Hq with ⟨%b, %xs, Hq, Hxs, Hxc, %hx, %nx, %zx⟩
  wp_auto
  cases hb : b.neg'
  all_goals
    wp_auto
    icases open_unary p q z x b xs hx nx zx $$ [$Hq $Hxs $Hxc $Hp] with
      ⟨%a, %ws, %d, Hp, Hws, Hwc, Hx, %ax, Hkeep⟩
    wp_method_call
    wp_auto
    ihave Ho : (operand (some DFrac.discard) one [W64 1] : IProp GF) $$ []
    · simp only [operand]; iexact Hwords
    have ao : sameInput (some DFrac.discard) a.abs' one ws [W64 1] := by simp [sameInput]
  focus
    wp_apply wp_add _ _ _ ws xs _ d _ ax ao nx no a.abs' rfl rfl $$ [$Hws $Hwc $Hx $Ho]
      as %u ⟨%us, Hu, Huc, -, Hx, -, %hn⟩
  rotate_left
  focus
    have hpos := natValue_pos xs (fun h => by have := zx h; simp [hb] at this) nx
    wp_apply wp_sub _ _ _ ws xs _ d _ ax ao nx no (by omega) $$ [$Hws $Hwc $Hx $Ho]
      as %u ⟨%us, Hu, Huc, -, Hx, -, %hn⟩
  all_goals
    ihave Hkeep := Hkeep $$ Hx
    iapply HΦ
    isplitl [Hp Hu Huc]
    · unfold ownInt
      iexists _, us
      iframe
      ipureintro
      have := natValue_nonneg xs
      simp only [hb, Bool.false_eq_true, ↓reduceIte] at hx ⊢
      refine ⟨by omega, hn.1, ?_⟩
      intro he
      have : natValue us = 0 := by rw [he]; rfl
      first | trivial | omega
    iexact Hkeep

end proof

end Perennial
