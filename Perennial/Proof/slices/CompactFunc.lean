/-
The proof of `slices.CompactFunc`.
-/
module

public import Perennial.Spec.slices.CompactFunc

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : slices.Assumptions]

theorem slices.CompactFunc.wp_proof :
    slices.CompactFunc.spec (GF := GF) (hG := hG) := by
  intro V _ _ Et _ S _ s xs f eqv
  wp_start as ⟨Hs, #Heq⟩
  iunfold slices.eqFuncAnswers at Heq
  ihave %Hlen := ownSlice_len _ _ _ $$ Hs
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hs
  wp_auto
  wp_if_destruct
  · have hc : slices.compactBy eqv xs = xs := by
      match xs, Hlen with
      | [], _ => rfl
      | [x], _ => rfl
      | x :: y :: l, h => exfalso; have := h.1; simp only [List.length_cons] at this; word
    have he : W64 (xs.length : Int) = s.len := by word
    rw [hc, he]; simp only [Nat.sub_self, List.replicate_zero, List.append_nil]
    iapply HΦ
    iexact Hs
  ihave HI : (∃ kv : w64, s_ptr ↦ s ∗ k_ptr ↦ kv ∗ s ↦* xs ∗
      ⌜1 ≤ sint.Z kv ∧ sint.Z kv ≤ sint.Z s.len ∧
      slices.compactBy eqv (xs.take (sint.nat kv)) = xs.take (sint.nat kv)⌝ : IProp GF) $$ [s k Hs]
  · iexists _; iframe; ipureintro
    refine ⟨by word, by word, ?_⟩
    match xs with
    | [] => rfl
    | x :: l => rfl
  wp_for HI
  icases HI with ⟨s, k, Hs, %Hinv⟩
  wp_auto
  cleanup_bool_decide
  wp_if_destruct
  · obtain ⟨a, ha⟩ : ∃ a, xs[sint.nat kv]? = some a := ⟨_, List.getElem?_eq_getElem (by word)⟩
    obtain ⟨b, hb⟩ : ∃ b, xs[sint.nat kv - 1]? = some b := ⟨_, List.getElem?_eq_getElem (by word)⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true (by constructor <;> word))]
    wp_apply wp_load_slice_index s (sint.Z kv) xs _ a (by word) $$ [Hs] with Hs
    · iframe Hs; ipureintro; exact ha
    rw [ite_eq_left_of_eq_true _ _ (eq_true (by constructor <;> word))]
    wp_apply wp_load_slice_index s (sint.Z (kv - W64 1)) xs _ b (by word) $$ [Hs] with Hs
    · iframe Hs; ipureintro
      rw [show (sint.Z (kv - W64 1)).toNat = sint.nat kv - 1 by word]; exact hb
    have hm : a ∈ xs ∧ b ∈ xs := ⟨List.mem_of_getElem? ha, List.mem_of_getElem? hb⟩
    ihave Hab := Heq $$ %a %b %hm
    wp_apply Hab as %r %hr
    wp_if_destruct
    rotate_left
    · have hab : eqv a b = true := hr.symm
      rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by word, by word, by word⟩)]
      wp_auto
      ihave HI2 : (∃ (w j : w64) (ys : List V), s_ptr ↦ s ∗ k_ptr ↦ w ∗
          s2_ptr ↦ slice.slice s V kv s.len ∗ k2_ptr ↦ j ∗ s ↦* ys ∗
          ⌜slices.CompactInv eqv xs ys (sint.nat kv) (sint.nat w) (sint.nat j) ∧
            1 ≤ sint.Z j ∧ sint.Z j ≤ sint.Z s.len - sint.Z kv ∧
            1 ≤ sint.Z w ∧ sint.Z w ≤ sint.Z s.len⌝ : IProp GF)
        $$ [s k s2 k2 Hs]
      · iexists kv, (W64 1), xs; iframe; ipureintro
        exact ⟨slices.compactInv_init xs _ (by word) a b ha hb hab Hinv.2.2,
          by word, by word, by word, by word⟩
      wp_for HI2
      icases HI2 with ⟨s, k, s2, k2, Hs, %HI⟩
      wp_auto
      cleanup_bool_decide
      obtain ⟨HI, hj1, hj2, hw1, hw2⟩ := HI
      have hly := HI.1
      have hwj := HI.2.1
      wp_if_destruct
      · obtain ⟨c, hc⟩ : ∃ c, ys[sint.nat kv + sint.nat j]? = some c :=
            ⟨_, List.getElem?_eq_getElem (by word)⟩
        obtain ⟨d, hd⟩ : ∃ d, ys[sint.nat kv + sint.nat j - 1]? = some d :=
            ⟨_, List.getElem?_eq_getElem (by word)⟩
        have hr1 : sliceIndexRef V (sint.Z j) (slice.slice s V kv s.len) =
            sliceIndexRef V (sint.Z kv + sint.Z j) s := by
          simp only [slice.slice, sliceIndexRef, ← go.arrayIndexRef_add]
        have hr2 : sliceIndexRef V (sint.Z (j - W64 1)) (slice.slice s V kv s.len) =
            sliceIndexRef V (sint.Z kv + sint.Z j - 1) s := by
          simp only [slice.slice, sliceIndexRef, ← go.arrayIndexRef_add]; congr 1; word
        rw [ite_eq_left_of_eq_true _ _ (eq_true (by constructor <;> word)), hr1]
        wp_apply wp_load_slice_index s _ ys _ c (by word) $$ [Hs] with Hs
        · iframe Hs; ipureintro
          rw [show (sint.Z kv + sint.Z j).toNat = sint.nat kv + sint.nat j by word]; exact hc
        rw [ite_eq_left_of_eq_true _ _ (eq_true (by constructor <;> word)), hr2]
        wp_apply wp_load_slice_index s _ ys _ d (by word) $$ [Hs] with Hs
        · iframe Hs; ipureintro
          rw [show (sint.Z kv + sint.Z j - 1).toNat = sint.nat kv + sint.nat j - 1 by word]
          exact hd
        have hm' : c ∈ xs ∧ d ∈ xs := by
          rw [HI.2.2.2 _ (by omega)] at hc hd
          exact ⟨List.mem_of_getElem? hc, List.mem_of_getElem? hd⟩
        ihave Hcd := Heq $$ %c %d %hm'
        wp_apply Hcd as %r' %hr'
        cases r'
        rotate_left
        · wp_auto
          wp_for_post
          iframe
          iexists w, (j + W64 1), ys
          iframe
          ipureintro
          refine ⟨?_, by word, by word, by word, by word⟩
          rw [show sint.nat (j + W64 1) = sint.nat j + 1 by word]
          exact HI.skip (by word) c d hc hd hr'.symm
        · wp_auto
          rw [ite_eq_left_of_eq_true _ _ (eq_true (by constructor <;> word)), hr1]
          wp_apply wp_load_slice_index s _ ys _ c (by word) $$ [Hs] with Hs
          · iframe Hs; ipureintro
            rw [show (sint.Z kv + sint.Z j).toNat = sint.nat kv + sint.nat j by word]; exact hc
          rw [ite_eq_left_of_eq_true _ _ (eq_true (by constructor <;> word))]
          wp_apply wp_store_slice_index s _ ys c $$ [Hs] as Hs
          · iframe Hs; ipureintro; constructor <;> word
          wp_for_post
          iframe
          iexists (w + W64 1), (j + W64 1), (ys.set (sint.nat w) c)
          iframe
          ipureintro
          refine ⟨?_, by word, by word, by word, by word⟩
          rw [show sint.nat (w + W64 1) = sint.nat w + 1 by word,
            show sint.nat (j + W64 1) = sint.nat j + 1 by word]
          exact HI.put (by word) c d hc hd hr'.symm
      · have hend : sint.nat kv + sint.nat j = xs.length := by word
        have hcx : ys.take (sint.nat w) = slices.compactBy eqv xs := by
          have := HI.2.2.1; rwa [hend, List.take_length] at this
        have hcl : (slices.compactBy eqv xs).length = sint.nat w := by
          rw [← hcx, List.length_take]; word
        rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by word, by word, by word⟩)]
        wp_auto
        icases (ownSlice_split_all w s _ ys (by constructor <;> word)).1 $$ Hs with ⟨Hs1, Hs2⟩
        wp_apply wp_slice_clear $$ Hs2 as Hs2
        rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by word, by word, by word⟩)]
        wp_auto
        wp_for_post
        ihave Hs := ownSlice_combine w s _ _ _ (W64 0) s.len
            (by constructor; (rw [List.length_take]; word); word) $$ Hs1 Hs2
        ihave Hs := ownSlice_trivial_slice_2 _ _ _ $$ Hs
        rw [hcl, hcx,
          show slice.slice s V (W64 0) w = slice.mk s.ptr (W64 (sint.nat w : Int)) s.cap from ?_,
          List.length_drop, hly]
        · iapply HΦ
          iexact Hs
        · simp only [slice.slice, sliceIndexRef, go.arrayIndexRef_0,
            show sint.Z (W64 0) = 0 from rfl]
          congr 1 <;> word
    · wp_for_post
      iframe
      iexists (kv + W64 1)
      iframe
      ipureintro
      refine ⟨by word, by word, ?_⟩
      rw [show sint.nat (kv + W64 1) = sint.nat kv + 1 by word, slices.compactBy_take_succ eqv xs _
          (by word) b a hb ha,
        ite_eq_right (Bool.eq_false_iff.1 hr.symm), Hinv.2.2, List.take_add_one, ha]
      rfl
  · have hk : sint.nat kv = xs.length := by word
    have hc : slices.compactBy eqv xs = xs := by
      have := Hinv.2.2; rwa [hk, List.take_length] at this
    have he : W64 (xs.length : Int) = s.len := by word
    rw [hc, he]; simp only [Nat.sub_self, List.replicate_zero, List.append_nil]
    iapply HΦ
    iexact Hs

end proof

end Perennial
