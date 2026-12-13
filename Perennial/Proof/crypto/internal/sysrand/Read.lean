/-
The proof of `crypto.internal.sysrand.Read`, over its Go model.
-/
module

public import Perennial.Spec.crypto.internal.sysrand.Read
public import Perennial.Spec.internal.gomodel.Choose
public import Perennial.Spec.internal.gomodel.ChooseUint64
public import Perennial.Spec.internal.gomodel.Exit

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : crypto.internal.sysrand.Assumptions]

theorem crypto.internal.sysrand.Read.wp_proof
    (wp_Choose : internal.gomodel.Choose.spec (GF := GF) (hG := hG))
    (wp_ChooseUint64 : internal.gomodel.ChooseUint64.spec (GF := GF) (hG := hG))
    (wp_Exit : internal.gomodel.Exit.spec (GF := GF) (hG := hG)) :
    crypto.internal.sysrand.Read.spec (GF := GF) (hG := hG) := by
  intro b xs
  wp_start as Hb
  wp_auto
  ihave %Hlen := ownSlice_len _ _ _ $$ Hb
  -- `forRange`'s counter is `i_ptr`, Go's `i` is `gi_ptr`
  rename_i gi_ptr
  irename : (gi_ptr ↦ zero_val w64 : IProp GF) => gi
  ihave HI : (∃ (j kv : w64) (ys : List w8),
      "i" ∷ i_ptr ↦ j ∗ "gi" ∷ gi_ptr ↦ kv ∗ "Hb" ∷ b ↦* ys ∗
      "%Hj" ∷ ⌜0 ≤ sint.Z j ∧ sint.Z j ≤ sint.Z b.len ∧ ys.length = xs.length⌝ : IProp GF) $$ [i gi Hb]
  · iexists W64 0, _, xs
    iframe
    ipureintro; word
  wp_for HI
  wp_if_destruct
  · -- the body: `b[i] = byte(gomodel.ChooseUint64())`
    have Hlt : (sint.Z j).toNat < ys.length := by word
    obtain ⟨x, Hx⟩ : ∃ x, ys[(sint.Z j).toNat]? = some x := ⟨_, List.getElem?_eq_getElem Hlt⟩
    simp only [show 0 ≤ sint.Z j ∧ sint.Z j < sint.Z b.len from ⟨Hj.1, Hif⟩, and_self, ↓reduceIte]
    wp_apply wp_load_slice_index b (sint.Z j) _ (DFrac.own 1) x Hj.1 $$ [Hb] as Hb
    · iframe; ipureintro; exact Hx
    wp_apply wp_ChooseUint64 as %u -
    simp only [show 0 ≤ sint.Z j ∧ sint.Z j < sint.Z b.len from ⟨Hj.1, Hif⟩, and_self, ↓reduceIte]
    wp_apply wp_store_slice_index b (sint.Z j) ys _ $$ [Hb] as Hb
    · iframe; ipureintro; word
    wp_for_post
    iframe
    iexists j + W64 1, j, _
    iframe
    ipureintro
    simp only [List.length_set]
    word
  · -- `if gomodel.Choose() { gomodel.Exit(2) }`
    wp_apply wp_Choose as %c -
    cases c
    · wp_auto
      iapply HΦ
      iexists ys
      iframe
      ipureintro; exact Hj.2.2
    · wp_auto
      wp_apply wp_Exit as Hf
      iexfalso
      iexact Hf

end proof

end Perennial
