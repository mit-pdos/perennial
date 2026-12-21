/-
The proof of `math/big.basicMul`.
-/
module

public import Perennial.Spec.math.big.basicMul
public import Perennial.Spec.math.big.addMulVVWW
public import Perennial.Proof.math.big.Operand
public import Perennial.Proof.math.big.BitUpdate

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

theorem math.big.basicMul.wp_proof
    (wp_addMulVVWW : math.big.addMulVVWW.spec (GF := GF) (hG := hG)) :
    math.big.basicMul.spec (GF := GF) (hG := hG) := fun z x y zs xs ys dx dy hl hp => by
  wp_start as ⟨Hz, Hx, Hy⟩
  ihave %hz := ownSlice_len $$ Hz
  ihave %hx := ownSlice_len $$ Hx
  ihave %hy := ownSlice_len $$ Hy
  ihave %wz := ownSlice_wf $$ Hz
  have he : x.len + y.len = z.len := by word
  have lz : zs.length = xs.length + ys.length := by rw [hz.1, hx.1, hy.1]; word
  wp_auto
  rw [he, ite_eq_left (by word)]
  wp_auto
  rw [← slice_slice_trivial (V := w64)]
  wp_apply wp_slice_clear $$ Hz as Hz
  rename_i gi_ptr
  irename : (gi_ptr ↦ zero_val w64 : IProp GF) => gi
  -- Each processed word of y extends the partial product by one word.
  ihave HI : (∃ (j g d : w64) (rs : List w64),
      "i" ∷ i_ptr ↦ j ∗ "gi" ∷ gi_ptr ↦ g ∗ "d" ∷ d_ptr ↦ d ∗
      "Hz" ∷ z ↦* (rs ++ List.replicate (ys.length - sint.nat j) (W64 0)) ∗
      "%Hj" ∷ ⌜0 ≤ sint.Z j ∧ sint.Z j ≤ sint.Z y.len ∧
        rs.length = xs.length + sint.nat j ∧
        natValue rs = natValue xs * natValue (ys.take (sint.nat j))⌝ : IProp GF) $$ [i gi d Hz]
  · iexists W64 0, _, _, List.replicate xs.length (W64 0)
    rw [show sint.nat (W64 0) = 0 from rfl, Nat.sub_zero, List.replicate_append_replicate, ← lz,
      show zero_val w64 = W64 0 from rfl]
    iframe
    ipureintro
    refine ⟨by decide, hy.2, by simp, ?_⟩
    rw [List.take_zero, natValue, Int.mul_zero]
    exact natValue_pad [] _
  wp_for HI
  by_cases Hif : sint.Z j < sint.Z y.len
  · obtain ⟨hj, _, lr, hv⟩ := Hj
    rw [decide_eq_true Hif]
    simp only [↓reduceIte]
    wp_auto
    let t := sint.nat j
    have hi : t < ys.length := by unfold t; rw [hy.1]; word
    have hb : 0 ≤ sint.Z j ∧ sint.Z j < sint.Z y.len := ⟨hj, Hif⟩
    rw [ite_eq_left hb]
    wp_apply wp_load_slice_index y (sint.Z j) ys dy ys[t] hj $$ [Hy] as Hy
    · iframe; ipureintro; exact List.getElem?_eq_getElem hi
    have hj' : sint.nat (j + W64 1) = t + 1 := by unfold t; word
    have ht : ys.length - sint.nat j = (ys.length - (t+1)) + 1 := by omega
    have hstep := natValue_take_step ys t ys[t] (List.getElem?_eq_getElem hi)
    rw [ht, List.replicate_succ]
    wp_if_destruct
    · wp_for_post
      iframe
      iexists j + W64 1, j, ys[t], rs ++ [W64 0]
      rw [hj', List.append_assoc, List.singleton_append]
      iframe
      ipureintro
      refine ⟨by word, by word, by rw [List.length_append, lr]; simp [t, Nat.add_assoc], ?_⟩
      rw [natValue_snoc, show uint.Z (W64 0) = 0 from rfl, hstep, Hif]
      simp [uint.Z, hv, t]
    let n := j + x.len
    have bn : 0 ≤ sint.Z j ∧ sint.Z j ≤ sint.Z n ∧ sint.Z n < sint.Z z.len := by unfold n; word
    have ln : rs.length = sint.nat n := by rw [lr, hx.1]; unfold n; word
    have lj : (rs.take t).length = t := by rw [List.length_take, Nat.min_eq_left (by omega)]
    have lm : (rs.drop t).length = xs.length := by rw [List.length_drop]; omega
    have hn : 0 ≤ sint.Z n ∧ sint.Z n ≤ sint.Z z.len := by omega
    icases (ownSlice_split_all n z _ _ hn).1 $$ Hz with ⟨Hz, Htail⟩
    rw [← ln, List.take_left, List.drop_left]
    icases (ownSlice_split j z _ rs (W64 0) n ⟨by decide, by word, bn.2.1⟩).1 $$ Hz
      with ⟨Hlo, Hmid⟩
    rw [show sint.nat j - sint.nat (W64 0) = t by unfold t; word]
    let mid := slice.slice z w64 j n
    ihave %hne := words_ne mid x (rs.drop t) xs dx (by omega) hp $$ [$Hmid $Hx]
    have hlen : x.len = mid.len := by change x.len = n - j; unfold n; word
    have h := wp_addMulVVWW mid mid x (rs.drop t) (rs.drop t) xs (DFrac.own 1) dx ys[t] (W64 0)
      rfl hlen (fun _ => rfl) (fun h => absurd h hne)
    simp only [otherWords, ↓reduceIte, ite_eq_right hne] at h
    rw [ite_eq_left (by word)]
    wp_auto
    rw [ite_eq_left (by word)]
    wp_auto
    wp_apply h $$ [Hmid Hx] as %c ⟨%out, Hmid, -, Hx, %hout⟩
    · iframe
    ihave %lo := ownSlice_len $$ Hmid
    have le : out.length = xs.length := by rw [lo.1, ← hlen, hx.1]
    let prod := rs.take t ++ out
    have lp : prod.length = sint.nat n := by rw [List.length_append, lj, le]; omega
    ihave Hprod := ownSlice_combine j z _ (rs.take t) out (W64 0) n
      ⟨by rw [lj]; unfold t; word, by decide, by word, bn.2.1⟩ $$ Hlo
    ihave Hprod := Hprod $$ Hmid
    ihave Hz := combine_words z n prod _ lp hn $$ [$Hprod $Htail]
    rw [BitVec.add_comm x.len j, ite_eq_left (by word)]
    wp_apply wp_store_slice_index z (sint.Z n) _ c $$ [Hz] as Hz
    · iframe; ipureintro
      rw [List.length_append, lp, List.length_cons]
      unfold sint.nat sint.Z at *; omega
    rw [List.set_append_right _ _ (Nat.le_of_eq lp), lp, Nat.sub_self, List.set_cons_zero]
    wp_for_post
    iframe
    iexists j + W64 1, j, ys[t], prod ++ [c]
    rw [hj', List.append_assoc prod [c], List.singleton_append]
    iframe
    ipureintro
    refine ⟨by word, by word, by rw [List.length_append, lp]; simp; omega, ?_⟩
    have hsplit := natValue_append (rs.take t) (rs.drop t)
    rw [List.take_append_drop, lj] at hsplit
    rw [lm, show uint.Z (W64 0) = 0 from rfl, Int.add_zero] at hout
    unfold prod
    rw [List.append_assoc, natValue_append, lj, natValue_snoc, le, hout, hstep]
    grind
  · obtain ⟨_, hj, _, hv⟩ := Hj
    rw [decide_eq_false Hif]
    simp only [Bool.false_eq_true, ↓reduceIte]
    wp_auto
    have he : sint.nat j = ys.length := by rw [hy.1]; word
    rw [he, List.take_length] at hv
    rw [he, Nat.sub_self, List.replicate_zero, List.append_nil]
    iapply HΦ
    iexists rs
    iframe
    ipureintro
    exact hv

end proof

end Perennial
