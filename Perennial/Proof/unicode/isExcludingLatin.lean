/-
The proof of `unicode.isExcludingLatin`.
-/
module

public import Perennial.Spec.unicode.isExcludingLatin
public import Perennial.Spec.unicode.is16

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : unicode.Assumptions]

theorem unicode.isExcludingLatin.wp_proof
    (wp_is16 : unicode.is16.spec (GF := GF) (hG := hG)) :
    unicode.isExcludingLatin.spec (GF := GF) (hG := hG) := fun tab r16 r32 off rs r => by
  wp_start as ⟨#Htab, #Hsl, %Hpre⟩
  obtain ⟨H32, Hoff0, HoffL, Hlin, Hst⟩ := Hpre
  ihave %Hlen := ownSlice_len _ _ _ $$ Hsl
  have hlenZ : sint.Z r16.len = rs.length := by
    obtain ⟨h1, h2⟩ := Hlen; simp only [sint.nat, sint.Z] at h1 h2 ⊢; omega
  icases (unicode.RangeTable.RangeTable_access_load_R16 _ _ DFrac.discard).access_strict
    $$ Htab with ⟨#HR16, -⟩
  icases (unicode.RangeTable.RangeTable_access_load_R32 _ _ DFrac.discard).access_strict
    $$ Htab with ⟨#HR32, -⟩
  icases (unicode.RangeTable.RangeTable_access_load_LatinOffset _ _ DFrac.discard).access_strict
    $$ Htab with ⟨#HLO, -⟩
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hsl
  wp_auto
  wp_if_destruct
  · have hne : 0 < rs.length := by omega
    have Hoffl := Hif
    have hn0 : ((sint.nat off : Nat) : Int) = sint.Z off := Int.toNat_of_nonneg Hoff0
    have hi1 : 0 ≤ sint.Z (r16.len - W64 1) ∧ sint.Z (r16.len - W64 1) < sint.Z r16.len := by
      constructor <;> word
    have hiZ : (sint.Z (r16.len - W64 1)).toNat = rs.length - 1 := by word
    have Hx : rs[(sint.Z (r16.len - W64 1)).toNat]? = some (rs.getLastD (Range16.mk 0 0 0)) := by
      rw [hiZ, List.getLastD_eq_getLast?, List.getLast?_eq_getElem?]
      rw [List.getElem?_eq_getElem (by omega)]; rfl
    rw [ite_eq_left_of_eq_true _ _ (eq_true hi1)]
    icases ownSlice_elem_acc _ _ r16 _ rs hi1.1 Hx $$ Hsl with ⟨#Hcr, -⟩
    icases (unicode.Range16.Range16_access_load_Hi _ _ DFrac.discard).access_strict
      $$ Hcr with ⟨#HHi, -⟩
    wp_auto
    wp_if_destruct
    · have hsb : 0 ≤ sint.Z off ∧ sint.Z off ≤ sint.Z r16.len ∧ sint.Z r16.len ≤ sint.Z r16.len :=
        ⟨Hoff0, by omega, Int.le_refl _⟩
      icases (ownSlice_slice off r16.len r16 DFrac.discard rs hsb).1 $$ Hsl with ⟨-, #Hsub, -⟩
      have hss : subslice (sint.nat off) (sint.nat r16.len) rs = rs.drop (sint.nat off) := by
        rw [subslice_def, ← Hlen.1, List.take_length]
      rw [hss]
      rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hsb.1, hsb.2.1, Hwf.2⟩)]
      wp_auto
      wp_apply wp_is16 _ _ _ $$ [Hsub]
      · iframe Hsub
        ipureintro
        refine ⟨Or.inl Hlin, fun rg h => Hst rg (List.mem_of_mem_drop h)⟩
      iintro -
      wp_auto
      have hw : (W16 (sint.Z r) : w16) = W16 (uint.Z r) := by
        apply BitVec.eq_of_toInt_eq; simp only [BitVec.toInt_ofInt]
        simp only [sint.Z, uint.Z]
        rw [BitVec.toInt_eq_toNat_bmod, Int.bmod_bmod_of_dvd (by decide)]
      have : exclLatin16 rs (sint.nat off) r = lin16 (List.drop (sint.nat off) rs) (W16 (sint.Z r)) := by
        unfold exclLatin16
        rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by omega, by word⟩), hw]
      rw [this]
      iapply HΦ; itrivial
    · have h0 : ¬ sint.Z (W64 0) < sint.Z r32.len := by rw [H32]; decide
      simp only [h0, decide_false]
      wp_auto
      have : exclLatin16 rs (sint.nat off) r = false := by
        unfold exclLatin16
        rw [ite_eq_right_of_eq_false _ _ (eq_false ?_)]
        rintro ⟨-, h⟩; apply Hif; word
      rw [this]
      iapply HΦ; itrivial
  · have h0 : ¬ sint.Z (W64 0) < sint.Z r32.len := by rw [H32]; decide
    simp only [h0, decide_false]
    wp_auto
    have : exclLatin16 rs (sint.nat off) r = false := by
      unfold exclLatin16
      rw [ite_eq_right_of_eq_false _ _ (eq_false ?_)]
      rintro ⟨h, -⟩; apply Hif; word
    rw [this]
    iapply HΦ; itrivial


end proof

end Perennial
