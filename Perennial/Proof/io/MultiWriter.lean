/-
The proof of `MultiWriter`.
-/
module

public import Perennial.Spec.io.MultiWriter

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : io.Assumptions]

theorem io.MultiWriter.wp_proof :
    io.MultiWriter.spec (GF := GF) (hG := hG) := by
  intro sl dq args
  wp_start as ⟨Hs, Hargs⟩
  ihave %Hlen := ownSlice_len $$ Hs
  rw [List.length_map] at Hlen
  wp_auto
  wp_apply wp_slice_make3 (V := GoInterface) (W64 0) sl.len ⟨by word, by word⟩ as %aw ⟨Haw, Hcap, -⟩
  ihave Hcap := (ownSliceCapZero_ownSliceCap (V := GoInterface) aw) $$ Hcap
  -- the first `j` arguments' writers are in `allWriters`
  ihave HI : (∃ (j : Nat) (r : GoSlice) (v : GoInterface), "i" ∷ i_ptr ↦ W64 (j : Int) ∗
      "Hs" ∷ sl ↦*{dq} args.map io.WriterArg.iface ∗ "Hargs" ∷ ([∗list] a ∈ args, a.own) ∗
      "all" ∷ allWriters_ptr ↦ r ∗ "Hr" ∷ r ↦* (args.take j).flatMap io.WriterArg.writers ∗
      "Hc" ∷ ownSliceCap GoInterface r (DFrac.own 1) ∗ "w" ∷ w_ptr ↦ v ∗
      "%Hj" ∷ ⌜j ≤ args.length⌝ : IProp GF) $$ [i Hs Hargs allWriters Haw Hcap w]
  · iexists 0, aw, _
    iframe
    ipureintro; omega
  wp_for HI
  by_cases hj : j < args.length
  · have hc : sint.Z (W64 (j : Int)) < sint.Z sl.len := by word
    have h0 : 0 ≤ sint.Z (W64 (j : Int)) := by word
    have hsj : (sint.Z (W64 (j : Int))).toNat = j := by word
    have hw1 : W64 (j : Int) + W64 1 = W64 ((j + 1 : Nat) : Int) := by word
    simp only [decide_eq_true hc, ↓reduceIte]
    wp_auto
    simp only [h0, hc, _root_.and_self, ↓reduceIte]
    have hx : args[j]? = some args[j] := List.getElem?_eq_getElem hj
    have htake : (args.take (j + 1)).flatMap io.WriterArg.writers =
        (args.take j).flatMap io.WriterArg.writers ++ args[j].writers := by
      rw [List.take_add_one, hx, List.flatMap_append]; simp
    wp_apply wp_load_slice_index sl (sint.Z (W64 (j : Int))) _ dq args[j].iface h0 $$ [Hs] as Hs
    · iframe; ipureintro; rw [hsj, List.getElem?_map, hx]; rfl
    icases BigSepL.bigSepL_lookup_acc hx $$ Hargs with ⟨Ha, Hback⟩
    ihave Hback := Hback $$ %args[j]
    rw [List.set_getElem_self]
    generalize args[j] = a at htake ⊢
    rcases a with x | ⟨m, dqm, mws⟩
    · -- not a `*multiWriter`: append it
      simp only [io.WriterArg.iface, io.WriterArg.writers] at htake ⊢
      rw [io.WriterArg.own_leaf]
      icases Ha with %hne
      ihave Hargs := Hback $$ []
      · ipureintro; exact hne
      have hf : ∀ oi, x = GoInterface.ok oi →
          oi.ty ≠ go.GoType.PointerType io.multiWriter.ty := by
        rintro ⟨t, v⟩ rfl rfl
        exact hne v rfl
      rcases x with oi | _
      case' ok => simp only [hf oi rfl, ↓reduceIte]
      all_goals
        wp_auto
        wp_apply wp_slice_literal (V := GoInterface) [_]
        isplitr
        · ipureintro; rfl
        iintro %s1 ⟨Hs1, -⟩
        wp_auto
        wp_apply wp_slice_append $$ [Hr Hc Hs1] as %r' ⟨Hr, Hc, -⟩
        · iframe
        wp_for_post
        iframe
        iexists j + 1, _, _
        rw [htake, ← hw1]
        iframe
        ipureintro; omega
    · -- a `*multiWriter`: append its writers
      simp only [io.WriterArg.iface, io.WriterArg.writers] at htake ⊢
      rw [io.WriterArg.own_multi]
      iunfold io.ownMultiWriter at Ha
      icases Ha with ⟨%msl, Hm, Hms⟩
      unfold interface.mkOk
      simp only [↓reduceIte]
      wp_auto
      wp_apply wp_slice_append $$ [Hr Hc Hms] as %r' ⟨Hr, Hc, Hms⟩
      · iframe
      ihave Hargs := Hback $$ [Hm Hms]
      · unfold io.ownMultiWriter
        iexists msl
        iframe
      wp_for_post
      iframe
      iexists j + 1, _, _
      rw [htake, ← hw1]
      iframe
      ipureintro; omega
  · have hc : ¬ sint.Z (W64 (j : Int)) < sint.Z sl.len := by word
    simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    wp_auto
    wp_alloc l as Hl
    wp_auto
    iStructNamed Hl
    iapply HΦ
    iframe Hs Hargs
    unfold io.ownMultiWriter
    iexists r
    rw [List.take_of_length_le (by omega)]
    iframe

end proof

end Perennial
