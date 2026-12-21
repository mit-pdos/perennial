/-
The proof of `math/big.fnorm`.
-/
module

public import Perennial.Spec.math.big.fnorm
public import Perennial.Spec.math.big.nlz
public import Perennial.Spec.math.big.lshVU
public import Perennial.Proof.math.big.DivisionScaling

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

theorem math.big.fnorm.wp_proof
    (wp_nlz : math.big.nlz.spec (GF := GF) (hG := hG))
    (wp_lsh : math.big.lshVU.spec (GF := GF) (hG := hG)) :
    math.big.fnorm.spec (GF := GF) (hG := hG) := fun m ws pos norm => by
  wp_start as Hm
  ihave %len := ownSlice_len $$ Hm
  wp_auto
  let a := wordAt ws (ws.length-1)
  have ne : a ≠ 0 := by
    have hw : ws ≠ [] := by intro h; simp [h] at pos
    rw [natNormalized,List.getLast?_eq_some_getLast hw,List.getLast_eq_getElem] at norm
    unfold a; rw [wordAt_eq _ _ (by omega)]
    exact fun h => norm (congrArg some h)
  rw [ite_eq_left (by word)]
  wp_apply wp_load_slice_index m (sint.Z (m.len-W64 1)) ws _ a (by word) $$ [Hm] as Hm
  · iframe; ipureintro
    rw [show (sint.Z (m.len-W64 1)).toNat = ws.length-1 by word,List.getElem?_eq_getElem (by omega)]
    unfold a; rw [wordAt_eq _ _ (by omega)]
  wp_apply wp_nlz a as %s %hs
  obtain ⟨lt,lo,hi⟩ := hs.resolve_left (fun h => ne h.1)
  have small : s.toNat < 64 := by word
  have bounds := scale_bounds ws s.toNat pos lo hi small
  wp_if_destruct
  · wp_apply wp_lsh m m slice.nil ws ws [] (DFrac.own 1) s rfl rfl pos ⟨by word,small⟩
      (fun i w h => .inl ⟨i,Nat.le_refl _,h,rfl⟩) $$ [$Hm] as %c ⟨%rs,Hm,-,%he⟩
    · iapply ownSlice_nil
    ihave %lr := ownSlice_len $$ Hm
    have hz : uint.Z c = 0 := by
      apply Classical.byContradiction; intro h
      have hc : 1 ≤ uint.Z c := by word
      have := Int.mul_le_mul_of_nonneg_left hc (Int.le_of_lt (radix_pos ws.length))
      have := natValue_nonneg rs
      omega
    rw [hz,Int.mul_zero,Int.add_zero] at he
    iapply HΦ; iexists rs; iframe; ipureintro
    exact ⟨small,he,by rw [he,show rs.length = ws.length by omega]; exact bounds.1⟩
  have hz : s.toNat = 0 := by word
  iapply HΦ; iexists ws; iframe; ipureintro
  simp only [hz,Int.pow_zero,Int.mul_one] at bounds ⊢
  exact ⟨by decide,trivial,bounds.1⟩


end proof

end Perennial
