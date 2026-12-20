/-
The proof of `math/big.Int.GobDecode`.
-/
module

public import Perennial.Spec.math.big.Int__GobDecode
public import Perennial.Spec.math.big.nat__setBytes
public import Perennial.Spec.fmt.Errorf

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

theorem math.big.Int.GobDecode.wp_proof
    (wp_Errorf : fmt.Errorf.spec (GF := GF) (hG := hG))
    (wp_setBytes : math.big.nat.setBytes.spec (GF := GF) (hG := hG)) :
    math.big.Int.GobDecode.spec (GF := GF) (hG := hG) := fun p x b bs dq => by
  wp_start as ⟨Hp, Hb⟩
  ihave %hb := ownSlice_len $$ Hb
  ihave %wb := ownSlice_wf $$ Hb
  iunfold ownInt at Hp
  icases Hp with ⟨%a, %ws, Hp, Hs, Hc, %hx⟩
  wp_auto
  wp_if_destruct
  · have he : bs = [] := List.eq_nil_of_length_eq_zero (by rw [hb.1]; word)
    subst bs
    iapply HΦ
    iframe Hb
    simp only [gobValue, ownGobValue, Bool.false_eq_true, false_and, ↓reduceIte]
    isplitr
    · ipureintro; trivial
    unfold ownInt
    iexists zero_val Int', []
    iframe Hp
    isplitr
    · iapply ownSlice_nil
    isplitr
    · iapply ownSliceCap_nil
    ipureintro
    exact ⟨rfl, by unfold natNormalized; decide, fun _ => rfl⟩
  have hl : 0 < bs.length := by rw [hb.1]; word
  obtain ⟨h, vs, rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos hl)
  rw [ite_eq_left (by word)]
  wp_apply wp_load_slice_index b (sint.Z (W64 0)) _ dq h (by decide) $$ [Hb] as Hb
  · iframe; ipureintro; rfl
  wp_if_destruct
  · rw [ite_eq_left (by word)]
    wp_auto
    wp_method_call
    wp_auto
    have h1 : 0 ≤ sint.Z (W64 1) ∧ sint.Z (W64 1) ≤ sint.Z b.len := by word
    icases (ownSlice_split_all (W64 1) b dq _ h1).1 $$ Hb with ⟨Hhead, Htail⟩
    rw [show (h :: vs).drop (sint.nat (W64 1)) = vs from rfl]
    wp_apply wp_setBytes _ ws _ vs dq $$ [$Hs $Hc $Htail] as %r ⟨%rs, Hr, Hrc, Htail, %hv⟩
    ihave Hb := (ownSlice_split_all (W64 1) b dq (h :: vs) h1).2 $$ [Hhead Htail]
    · rw [show (h :: vs).drop (sint.nat (W64 1)) = vs from rfl]
      iframe
    iapply HΦ
    iframe Hb
    simp only [gobValue, ite_eq_left Hif]
    isplitr
    · ipureintro; trivial
    unfold ownGobValue
    split
    · rename_i hneg
      have he : rs = [] := by
        apply Classical.byContradiction
        intro hne
        have := natValue_pos rs hne hv.1
        omega
      subst rs
      iexists _
      iframe
      ipureintro
      exact hneg.1
    rename_i hnot
    unfold ownInt
    iexists _, rs
    iframe
    ipureintro
    refine ⟨by rw [hv.2], hv.1, ?_⟩
    intro he
    have hzero : byteValue vs = 0 := by rw [← hv.2, he]; rfl
    simp [hzero] at hnot
    simp [hnot]
  wp_apply wp_slice_literal (V := GoInterface) [interface.mkOk go.byte #(h >>> W64 1)]
  isplitr
  · ipureintro; rfl
  iintro %sl ⟨Hsl, -⟩
  wp_apply wp_Errorf _ _ _ _ $$ [Hsl] as %err ⟨-, -⟩
  · iframe
    iapply fmt.argsOk_of_argsWf
    exact fmt.ArgsWf.cons_int _ _ _ (.uint8 _) fmt.ArgsWf.nil
  iapply HΦ
  iframe Hb
  simp only [gobValue, ite_eq_right Hif]
  isplitr
  · ipureintro; intro h; contradiction
  unfold ownInt
  iexists a, ws
  iframe
  ipureintro
  exact hx

end proof

end Perennial
