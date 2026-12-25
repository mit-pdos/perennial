/-
The proof of `multiWriter__Write`.
-/
module

public import Perennial.Spec.io.multiWriter__Write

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

theorem io.multiWriter.Write.wp_proof :
    io.multiWriter.Write.spec (GF := GF) (hG := hG) := by
  intro l dq dq' ws p bs sw S E
  wp_start as ⟨Hl, Hp, #Hsw, HS, Hws⟩
  iunfold io.ownMultiWriter at Hl
  icases Hl with ⟨%sl, Hl, Hsl⟩
  ihave %Hlen := ownSlice_len $$ Hsl
  rw [List.length_map] at Hlen
  wp_auto
  -- the first `j` writers have written all of `p`
  ihave HI : (∃ (j : Nat) (nv : w64) (ev v : GoInterface), "i" ∷ i_ptr ↦ W64 (j : Int) ∗
      "Hsl" ∷ sl ↦*{dq} ws.map interface.ok ∗ "Hp" ∷ p ↦*{dq'} bs ∗ "HS" ∷ S j ∗
      "Hws" ∷ ([∗list] k ↦ w ∈ ws.drop j,
        io.writeSpec w p dq' bs (S (j + k)) (io.writeOr p.len (S (j + k + 1)) (E (j + k)))) ∗
      "n" ∷ n_ptr ↦ nv ∗ "err" ∷ err_ptr ↦ ev ∗ "w" ∷ w_ptr ↦ v ∗
      "%Hj" ∷ ⌜j ≤ ws.length⌝ : IProp GF) $$ [i Hsl Hp HS Hws n err w]
  · iexists 0, _, _, _
    simp only [Nat.zero_add, List.drop_zero]
    iframe
    ipureintro; omega
  wp_for HI
  by_cases hj : j < ws.length
  · have hc : sint.Z (W64 (j : Int)) < sint.Z sl.len := by word
    have h0 : 0 ≤ sint.Z (W64 (j : Int)) := by word
    have hsj : (sint.Z (W64 (j : Int))).toNat = j := by word
    have hw1 : W64 (j : Int) + W64 1 = W64 ((j + 1 : Nat) : Int) := by word
    simp only [decide_eq_true hc, ↓reduceIte]
    wp_auto
    simp only [h0, hc, _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index sl (sint.Z (W64 (j : Int))) _ dq (interface.ok ws[j]) h0 $$ [Hsl]
      as Hsl
    · iframe; ipureintro; rw [hsj, List.getElem?_map, List.getElem?_eq_getElem hj]; rfl
    rw [List.drop_eq_getElem_cons hj]
    icases BigSepL.bigSepL_cons.1 $$ Hws with ⟨Hw, Hws⟩
    simp only [Nat.add_zero, ← Nat.add_assoc]
    iunfold io.writeSpec at Hw
    wp_apply Hw $$ HS Hp as %n' %e Hp HQ
    iunfold io.writeOr at HQ
    icases HQ with (⟨%hok, HS⟩ | ⟨%hbad, HE⟩)
    · -- all of `p` written: the next writer
      obtain ⟨hn, he⟩ := hok
      subst hn he
      wp_auto
      wp_for_post
      iframe
      iexists j + 1, _, _, _
      simp only [Nat.add_right_comm j 1]
      rw [← hw1]
      iframe
      ipureintro; omega
    · -- stop
      ihave Hl : io.ownMultiWriter l dq (ws.map interface.ok) $$ [Hl Hsl]
      · unfold io.ownMultiWriter
        iexists sl
        iframe
      rcases e with ei | _
      · -- with an error
        wp_auto
        wp_for_post
        iapply HΦ
        iframe Hl Hp
        iright
        iexists j, _
        iframe HE
        ipureintro
        exact ⟨hj, hbad, (nomatch ·), fun _ => rfl⟩
      · -- short, without an error
        have hne : n' ≠ p.len := fun h => hbad ⟨h, rfl⟩
        wp_auto
        rw [_root_.decide_eq_false hne]
        wp_auto
        wp_for_post
        iapply HΦ
        iframe Hl Hp
        iright
        iexists j, _
        iframe HE
        ipureintro
        exact ⟨hj, hbad, fun _ => rfl, fun h => absurd rfl h⟩
  · have hc : ¬ sint.Z (W64 (j : Int)) < sint.Z sl.len := by word
    simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    wp_auto
    iapply HΦ
    isplitl [Hl Hsl]
    · unfold io.ownMultiWriter
      iexists sl
      iframe
    iframe Hp
    ileft
    rw [show j = ws.length by omega]
    iframe HS
    ipureintro; exact ⟨rfl, rfl⟩

end proof

end Perennial
