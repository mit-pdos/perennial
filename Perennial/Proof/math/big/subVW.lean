/-
The proof of `math/big.subVW`.
-/
module

public import Perennial.Spec.math.big.subVW
public import Perennial.Spec.math.bits.Sub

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

theorem math.big.subVW.wp_proof
    (wp_Sub : math.bits.Sub.spec (GF := GF) (hG := hG)) :
    math.big.subVW.spec (GF := GF) (hG := hG) := fun z x y zs xs dx hx ax => by
  wp_start as ⟨Hz, Hx⟩
  ihave %hz := ownSlice_len $$ Hz
  ihave %lx := otherWords_length z x zs xs dx hx hz.1 ax $$ Hx
  wp_auto
  rw [decide_eq_true hx]
  wp_auto
  wp_if_destruct
  · have he : zs = [] := List.eq_nil_of_length_eq_zero (by rw [hz.1]; word)
    have he' : xs = [] := List.eq_nil_of_length_eq_zero (by rw [lx, he]; rfl)
    iapply HΦ
    iexists zs
    iframe
    ipureintro
    simp [he, he', natValue, radix]
  have hp := hz.2
  have iz : 0 < zs.length := by rw [hz.1]; word
  have ix : 0 < xs.length := by omega
  let a := xs[0]
  rw [ite_eq_left (show 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z x.len by word)]
  wp_apply wp_read_input z x zs xs dx (sint.Z (W64 0)) a (by decide) (List.getElem?_eq_getElem ix)
    (fun h => by rw [ax h]) $$ [$Hz $Hx] as ⟨Hz, Hx⟩
  wp_apply wp_Sub a y (W64 0) (by decide) as %r %f %hf
  rw [ite_eq_left (show 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z z.len by word)]
  wp_apply wp_store_slice_index z (sint.Z (W64 0)) zs r $$ [Hz] as Hz
  · iframe; ipureintro; word
  have bx : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z x.len := by word
  have bz : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z z.len := by word
  have hsum : natValue ((zs.set 0 r).take 1) - radix 1 * uint.Z f =
      natValue (xs.take 1) - uint.Z y := by
    rw [natValue_store_step _ _ _ iz, natValue_take_step _ _ a (List.getElem?_eq_getElem ix)]
    simp [radix, natValue]
    have h0 : uint.Z (W64 0) = 0 := rfl
    omega
  wp_if_destruct
  · have hfinish := natValue_restore (zs.set 0 r) xs 1 (by simp [lx])
    have hres : natValue ((zs.set 0 r).take 1 ++ xs.drop 1) - radix zs.length * uint.Z (W64 0) =
        natValue xs - uint.Z y := by
      simp only [show uint.Z (W64 0) = 0 from rfl, Int.mul_zero] at hsum ⊢
      omega
    rw [ite_eq_left bz]
    wp_auto
    rw [ite_eq_left bx]
    wp_auto
    wp_if_destruct
    · simp only [sliceIndexRef, show sint.Z (W64 0) = 0 from rfl, go.arrayIndexRef_0] at Hif
      rw [restore_eq _ _ _ (by
        intro n hn
        rw [List.getElem?_set_ne (by omega), ax Hif.symm])] at hres
      iapply HΦ
      iexists zs.set 0 r
      iframe
      ipureintro
      exact ⟨fun _ => by decide, hres⟩
    have hn : x.ptr ≠ z.ptr := by
      intro he
      apply Hif
      unfold sliceIndexRef
      rw [he]
    unfold otherWords
    rw [ite_eq_right hn]
    ihave %wz := ownSlice_wf $$ Hz
    ihave %wx := ownSlice_wf $$ Hx
    rw [ite_eq_left (show 0 ≤ sint.Z (W64 1) ∧ sint.Z (W64 1) ≤ sint.Z z.len ∧
        sint.Z z.len ≤ sint.Z z.cap by word)]
    wp_auto
    rw [ite_eq_left (show 0 ≤ sint.Z (W64 1) ∧ sint.Z (W64 1) ≤ sint.Z x.len ∧
        sint.Z x.len ≤ sint.Z x.cap by word)]
    wp_apply wp_copy_suffix z x _ _ dx (W64 1) hx (by word) $$ [$Hz $Hx] as %n ⟨Hz, Hx⟩
    iapply HΦ
    iexists (zs.set 0 r).take 1 ++ xs.drop 1
    iframe
    ipureintro
    exact ⟨fun _ => by decide, hres⟩
  have hf1 : uint.Z f = 1 := by word
  rw [hf1, Int.mul_one] at hsum
  ihave HI : (∃ (j : w64) (rs : List w64),
      "i" ∷ i_ptr ↦ j ∗ "Hz" ∷ z ↦* rs ∗
      "%Hj" ∷ ⌜1 ≤ sint.Z j ∧ sint.Z j ≤ sint.Z z.len ∧ rs.length = zs.length ∧
        (∀ n, sint.nat j ≤ n → rs[n]? = zs[n]?) ∧
        natValue (rs.take (sint.nat j)) - radix (sint.nat j) =
          natValue (xs.take (sint.nat j)) - uint.Z y⌝ : IProp GF) $$ [i Hz]
  · iexists W64 1, zs.set 0 r
    iframe
    ipureintro
    refine ⟨by decide, by word, by simp, ?_, hsum⟩
    intro n hn
    exact List.getElem?_set_ne (by change 1 ≤ n at hn; omega)
  wp_for HI
  wp_if_destruct
  · obtain ⟨hj, _, lr, ht, hval⟩ := Hj
    let t := sint.nat j
    have hi : t < zs.length := by unfold t; rw [hz.1]; word
    have ir : t < rs.length := by omega
    have it : t < xs.length := by omega
    let b := xs[t]
    have hb : 0 ≤ sint.Z j ∧ sint.Z j < sint.Z z.len := by word
    rw [ite_eq_left (show 0 ≤ sint.Z j ∧ sint.Z j < sint.Z x.len by rw [hx]; exact hb)]
    wp_apply wp_read_input z x rs xs dx _ b hb.1 (List.getElem?_eq_getElem it)
      (fun h => by rw [ax h]; exact ht t (Nat.le_refl _)) $$ [$Hz $Hx] as ⟨Hz, Hx⟩
    have hnext : sint.nat (j + W64 1) = t + 1 := by unfold t; word
    have htail (v : w64) : ∀ n, t + 1 ≤ n → (rs.set t v)[n]? = zs[n]? := by
      intro n hn
      rw [List.getElem?_set_ne (by omega)]
      exact ht n (Nat.le_of_succ_le hn)
    change natValue (rs.take t) - radix t = natValue (xs.take t) - uint.Z y at hval
    wp_if_destruct
    · rw [ite_eq_left hb]
      wp_apply wp_store_slice_index z (sint.Z j) rs (~~~W64 0) $$ [Hz] as Hz
      · iframe; ipureintro; word
      wp_for_post
      iframe
      iexists j + W64 1, rs.set t (~~~W64 0)
      iframe
      ipureintro
      rw [hnext]
      refine ⟨by word, by word, by simp [lr], htail _, ?_⟩
      rw [natValue_store_step _ _ _ ir, natValue_take_step _ _ b (List.getElem?_eq_getElem it),
        radix_succ]
      have hw : uint.Z (~~~W64 0) - 2 ^ 64 = uint.Z b - 1 := by word
      have := congrArg (fun v => radix t * v) hw
      grind
    rw [ite_eq_left hb]
    let v := b - W64 1
    wp_apply wp_store_slice_index z (sint.Z j) rs v $$ [Hz] as Hz
    · iframe; ipureintro; word
    let us := rs.set t v
    have hres : natValue (us.take (t + 1) ++ xs.drop (t + 1)) -
        radix zs.length * uint.Z (W64 0) = natValue xs - uint.Z y := by
      have hfinish := natValue_restore us xs (t + 1) (by simp [us, lr, lx])
      unfold us at *
      rw [natValue_store_step _ _ _ ir, natValue_take_step _ _ b (List.getElem?_eq_getElem it)] at hfinish
      have hw : uint.Z v = uint.Z b - 1 := by unfold v; word
      rw [hw] at hfinish
      rw [show uint.Z (W64 0) = 0 from rfl, Int.mul_zero]
      grind
    rw [ite_eq_left bz]
    wp_auto
    rw [ite_eq_left bx]
    wp_auto
    wp_if_destruct
    · simp only [sliceIndexRef, show sint.Z (W64 0) = 0 from rfl, go.arrayIndexRef_0] at Hif
      rw [restore_eq _ _ _ (by rw [ax Hif.symm]; exact htail v)] at hres
      wp_for_post
      iapply HΦ
      iexists us
      iframe
      ipureintro
      exact ⟨fun _ => by decide, hres⟩
    have hn : x.ptr ≠ z.ptr := by
      intro he
      apply Hif
      unfold sliceIndexRef
      rw [he]
    unfold otherWords
    rw [ite_eq_right hn]
    ihave %wz := ownSlice_wf $$ Hz
    ihave %wx := ownSlice_wf $$ Hx
    rw [ite_eq_left (show 0 ≤ sint.Z (j + W64 1) ∧ sint.Z (j + W64 1) ≤ sint.Z z.len ∧
        sint.Z z.len ≤ sint.Z z.cap by word)]
    wp_auto
    rw [ite_eq_left (show 0 ≤ sint.Z (j + W64 1) ∧ sint.Z (j + W64 1) ≤ sint.Z x.len ∧
        sint.Z x.len ≤ sint.Z x.cap by word)]
    wp_apply wp_copy_suffix z x _ _ dx (j + W64 1) hx (by word) $$ [$Hz $Hx] as %n ⟨Hz, Hx⟩
    rw [hnext]
    wp_for_post
    iapply HΦ
    iexists us.take (t + 1) ++ xs.drop (t + 1)
    iframe
    ipureintro
    exact ⟨fun _ => by decide, hres⟩
  · obtain ⟨_, hj, lr, _, hval⟩ := Hj
    have he : sint.nat j = zs.length := by rw [hz.1]; word
    rw [he, List.take_of_length_le (by omega), List.take_of_length_le (by omega)] at hval
    iapply HΦ
    iexists rs
    iframe
    ipureintro
    rw [show uint.Z (W64 1) = 1 from rfl, Int.mul_one]
    exact ⟨fun _ => by decide, hval⟩

end proof

end Perennial
