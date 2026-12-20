/-
The proof of `math/big.addTo`.
-/
module

public import Perennial.Spec.math.big.addTo
public import Perennial.Spec.math.big.addVV
public import Perennial.Spec.math.big.addVW
public import Perennial.Proof.math.big.Operand
public import Perennial.Proof.math.big.Carry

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

theorem math.big.addTo.wp_proof
    (wp_addVV : math.big.addVV.spec (GF := GF) (hG := hG))
    (wp_addVW : math.big.addVW.spec (GF := GF) (hG := hG)) :
    math.big.addTo.spec (GF := GF) (hG := hG) := fun z x zs xs dq hle => by
  wp_start as ⟨Hz, Hx⟩
  ihave %hz := ownSlice_len $$ Hz
  ihave %hx := ownSlice_len $$ Hx
  ihave %wz := ownSlice_wf $$ Hz
  ihave %wx := ownSlice_wf $$ Hx
  have hb : 0 ≤ sint.Z x.len ∧ sint.Z x.len ≤ sint.Z z.len := by word
  wp_auto
  wp_if_destruct
  rotate_left
  · iapply HΦ
    iexists zs
    iframe
    ipureintro
    have he : xs = [] := List.eq_nil_of_length_eq_zero (by word)
    exact ⟨W64 0, by simp only [he, natValue, show uint.Z (W64 0) = 0 from rfl, Int.mul_zero]⟩
  let n := sint.nat x.len
  let zl := slice.slice z w64 (W64 0) x.len
  have hn : n ≤ zs.length := by rw [hx.1] at hle; exact hle
  have ll : (zs.take n).length = n := by rw [List.length_take, Nat.min_eq_left hn]
  icases (ownSlice_split_all x.len z _ zs hb).1 $$ Hz with ⟨Hl, Hh⟩
  ihave %hne := words_ne zl x (zs.take n) xs dq (by rw [ll]; unfold n; word) (by word) $$ [$Hl $Hx]
  have h := wp_addVV zl zl x (zs.take n) (zs.take n) xs (DFrac.own 1) dq rfl
    (slice_prefix_len _ _).1.symm (fun _ => rfl) (fun h => absurd h hne)
  simp only [otherWords, ↓reduceIte, ite_eq_right hne] at h
  rw [ite_eq_left (by word)]
  wp_auto
  rw [ite_eq_left (by word)]
  wp_auto
  rw [ite_eq_left (by word), ← slice_slice_trivial (V := w64) x]
  wp_apply h $$ [Hl Hx] as %c ⟨%lo, Hl, -, Hx, %hc⟩
  · iframe
  ihave %hl := ownSlice_len $$ Hl
  have llo : lo.length = n := by rw [hl.1, show zl.len = x.len from (slice_prefix_len _ _).1]
  have low := hc.2
  rw [ll] at low
  wp_if_destruct
  focus
    let f := W64 0
    let hi := zs.drop n
    have sum := add_join zs xs lo hi n (W64 0) f hn llo low
      (by simp only [hi, f, show uint.Z (W64 0) = 0 from rfl, Int.mul_zero])
  rotate_left
  focus
    wp_if_destruct
    focus
      rw [ite_eq_left (by word)]
      wp_auto
      rw [ite_eq_left (by word)]
      wp_auto
      let zh := slice.slice z w64 x.len z.len
      have hw := wp_addVW zh zh c (zs.drop n) (zs.drop n) (DFrac.own 1) rfl (fun _ => rfl)
      simp only [otherWords, ↓reduceIte] at hw
      wp_apply hw $$ [Hh] as %f ⟨%hi, Hh, -, %hf⟩
      · iframe
      ihave %lh := ownSlice_len $$ Hh
      have le : hi.length = (zs.drop n).length := by
        rw [lh.1, List.length_drop, hz.1]; unfold zh n slice.slice; word
      have sum := add_join zs xs lo hi n c f hn llo low (by rw [le]; exact hf.2)
    rotate_left
    focus
      let f := c
      let hi := zs.drop n
      have hnil : hi = [] := List.drop_eq_nil_of_le (by unfold n; rw [hz.1]; word)
      have sum := add_join zs xs lo hi n c f hn llo low
        (by change natValue hi + radix hi.length * uint.Z c = natValue hi + _; rw [hnil]; simp [radix])
  all_goals
    ihave Hz := combine_words z x.len lo hi llo hb $$ [$Hl $Hh]
    iapply HΦ
    iexists lo ++ hi
    iframe
    ipureintro
    rw [natValue_snoc] at sum
    exact ⟨f, sum⟩

end proof

end Perennial
