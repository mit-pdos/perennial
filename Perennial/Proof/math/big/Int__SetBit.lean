/-
The proof of `math/big.Int.SetBit`.
-/
module

public import Perennial.Spec.math.big.Int__SetBit
public import Perennial.Spec.math.big.nat__setBit
public import Perennial.Spec.math.big.nat__add
public import Perennial.Spec.math.big.nat__sub
public import Perennial.Proof.math.big.Unary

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

theorem math.big.Int.SetBit.wp_proof
    (wp_setBit : math.big.nat.setBit.spec (GF := GF) (hG := hG))
    (wp_add : math.big.nat.add.spec (GF := GF) (hG := hG))
    (wp_sub : math.big.nat.sub.spec (GF := GF) (hG := hG)) :
    math.big.Int.SetBit.spec (GF := GF) (hG := hG) := fun p q z x i b hi hb => by
  wp_start as ⟨Hq, Hp⟩
  iunfold ownInt at Hq
  icases Hq with ⟨%a, %xs, Hq, Hxs, Hxc, %hx, %nx, %zx⟩
  wp_auto
  rw [decide_eq_false (show ¬sint.Z i < sint.Z (W64 0) by word)]
  wp_auto
  icases natOne_of_init $$ Hpkg with ⟨%one, #Hone, #Hwords⟩
  cases ha : a.neg'
  all_goals
    wp_auto
    icases open_unary p q z x a xs hx nx zx $$ [$Hq $Hxs $Hxc $Hp] with
      ⟨%c, %ws, %d, Hp, Hws, Hwc, Hx, %ax, Hkeep⟩
    wp_method_call
    wp_auto
  · wp_apply wp_setBit _ _ ws xs d i b ax nx hb $$ [$Hws $Hwc $Hx]
      as %u ⟨%us, Hu, Huc, Hx, %hn⟩
    ihave Hkeep := Hkeep $$ Hx
    iapply HΦ
    iexists natValue us
    iframe Hkeep
    isplitl
    · unfold ownInt
      iexists _, us
      iframe
      ipureintro
      exact ⟨rfl, hn.1, fun _ => rfl⟩
    ipureintro
    simp only [ha, Bool.false_eq_true, ↓reduceIte] at hx
    rw [hx]
    exact hn.2
  have no : natNormalized [W64 1] := by unfold natNormalized; decide
  have vo : natValue [W64 1] = 1 := rfl
  have hp := natValue_pos xs (fun h => by have := zx h; simp [ha] at this) nx
  ihave Ho : (operand (some DFrac.discard) one [W64 1] : IProp GF) $$ []
  · simp only [operand]; iexact Hwords
  wp_apply wp_sub _ _ _ ws xs _ d (some DFrac.discard) ax (by simp [sameInput]) nx no (by omega)
    $$ [$Hws $Hwc $Hx $Ho] as %u ⟨%us, Hu, Huc, -, Hx, Ho, %hn⟩
  ihave Hkeep := Hkeep $$ Hx
  wp_method_call
  wp_auto
  have flip : uint.Z (b ^^^ W64 1) = 1 - uint.Z b := by
    rcases (show b = W64 0 ∨ b = W64 1 by word) with h | h <;> rw [h] <;> rfl
  ihave Hnil : (operand none u us : IProp GF) $$ []
  · unfold operand; ipureintro; trivial
  wp_apply wp_setBit u u us us none i (b ^^^ W64 1) (by simp [sameInput]) hn.1 (by rw [flip]; word)
    $$ [$Hu $Huc $Hnil] as %v ⟨%vs, Hv, Hvc, -, %hv⟩
  wp_method_call
  wp_auto
  ihave Hnil : (operand none v vs : IProp GF) $$ []
  · unfold operand; ipureintro; trivial
  wp_apply wp_add v v one vs vs _ none (some DFrac.discard) (by simp [sameInput])
    (by simp [sameInput]) hv.1 no v rfl rfl $$ [$Hv $Hvc $Hnil $Ho] as %r ⟨%rs, Hr, Hrc, -, -, -, %hr⟩
  ihave %hl := ownSlice_len $$ Hr
  have hrp : 0 < natValue rs := by have := natValue_nonneg vs; omega
  have hne : rs ≠ [] := fun h => by rw [h, natValue] at hrp; contradiction
  have hlen : sint.Z (W64 0) < sint.Z r.len := by
    have h : 0 < rs.length := List.length_pos_iff.mpr hne
    rw [hl.1] at h
    word
  rw [decide_eq_true hlen]
  iapply HΦ
  iexists -natValue rs
  iframe Hkeep
  isplitl
  · unfold ownInt
    iexists _, rs
    iframe
    ipureintro
    exact ⟨rfl, hr.1, fun h => absurd h hne⟩
  ipureintro
  have he : x = -natValue xs := by simpa [ha] using hx
  intro m
  rw [he, bitAt_neg _ hrp, bitAt_neg _ hp, show natValue rs - 1 = natValue vs by omega,
    hv.2 m, flip, hn.2, vo]
  split <;> omega

end proof

end Perennial
