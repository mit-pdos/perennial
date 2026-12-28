/-
The proof of `reflect.Append`.
-/
module

public import Perennial.Spec.reflect.Append
public import Perennial.Spec.reflect.Value__Len
public import Perennial.Spec.reflect.Value__extendSlice
public import Perennial.Spec.reflect.Value__Index
public import Perennial.Spec.reflect.Value__Set
public import Perennial.Proof.internal.reflectlite.Base

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : reflect.Assumptions]

/-- One step of `Append`'s loop: storing `ys[j]` at `xs.length + j`. -/
theorem reflect.Append.set_step {α : Type} (xs ys zs : List α) (j : Nat) (y : α)
    (hy : ys[j]? = some y) (hl : zs.length = ys.length) :
    (xs ++ (ys.take j ++ zs.drop j)).set (xs.length + j) y =
      xs ++ (ys.take (j + 1) ++ zs.drop (j + 1)) := by
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hy
  rw [List.set_append_right _ _ (by omega), Nat.add_sub_cancel_left,
    List.set_append_right _ _ (by simp; omega), List.length_take, Nat.min_eq_left (by omega),
    Nat.sub_self, List.drop_eq_getElem_cons (by omega : j < zs.length), List.set_cons_zero,
    List.take_succ_eq_append_getElem hj, List.append_assoc, List.singleton_append]

theorem reflect.Append.wp_proof
    (wp_Len : reflect.Value.Len.spec (GF := GF) (hG := hG))
    (wp_extendSlice : reflect.Value.extendSlice.spec (GF := GF) (hG := hG))
    (wp_Index : reflect.Value.Index.spec (GF := GF) (hG := hG))
    (wp_Set : reflect.Value.Set.spec (GF := GF) (hG := hG)) :
    reflect.Append.spec (GF := GF) (hG := hG) := by
  haveI : go.NotInterface go.uintptr := ⟨by simp [go.uintptr]⟩
  intro V _ _ S E uE _ _ _ _ _ kE v q dq s xs xsl dqx xvs dqy ys hkE hi hnl hid htyp hptr hk hro hov
  wp_start as ⟨Hq, Hs, Hcap, Hxsl, Hxs⟩
  ihave %Hwf := ownSlice_wf $$ Hs
  ihave %Hls := ownSlice_len $$ Hs
  ihave %Hlx := ownSlice_len $$ Hxsl
  ihave %Hly := (BigSepL2.bigSepL2_length (PROP := IProp GF)) $$ Hxs
  try wp_auto
  wp_method_call; wp_call
  unfold Slice'
  try wp_auto
  try simp only [hk]
  try wp_auto
  wp_apply wp_Len.1 (S := S) (E := E) v q dq s htyp hptr hk $$ [$Hq] as Hq
  try wp_auto
  wp_apply wp_extendSlice (V := V) (S := S) (E := E) v q dq s xs xsl.len htyp hptr hk hro
    (by word) hov $$ [$Hq $Hs $Hcap] as %q' %s' %zs ⟨Hq, Hq', Hs, Hcap, %hzs⟩
  try wp_auto
  ihave %Hls' := ownSlice_len $$ Hs
  rename_i ig_ptr
  have hln : ys.length = sint.nat xsl.len := by omega
  have hlen' : sint.Z s'.len = sint.Z s.len + sint.Z xsl.len := by
    have h := Hls'.1
    rw [List.length_append, hzs, Hls.1] at h
    word
  have hf31 : (W64 23 ||| W64 128 : w64) &&& W64 31 = W64 23 := by decide
  have hf96 : (W64 23 ||| W64 128 : w64) &&& W64 96 = W64 0 := by decide
  -- the range loop's index, apart from Go's variable `i`
  ihave Hidx : iprop(i_ptr ↦ (W64 0 : w64)) $$ [i]
  · iexact i
  ihave HI : (∃ (j k : w64) (w : Value),
      "Hidx" ∷ i_ptr ↦ j ∗ "i" ∷ ig_ptr ↦ k ∗ "v" ∷ v_ptr ↦ w ∗
      "Hs" ∷ s' ↦* (xs ++ (ys.take (sint.nat j) ++ zs.drop (sint.nat j))) ∗
      "Hxsl" ∷ xsl ↦*{dqx} xvs ∗
      "Hxs" ∷ ([∗list] x;y ∈ xvs;ys, x.holds E dqy y ∗ ⌜x.flag' &&& W64 96 = W64 0⌝) ∗
      "Hq'" ∷ q' ↦ s' ∗
      "%Hj" ∷ ⌜0 ≤ sint.Z j ∧ sint.Z j ≤ sint.Z xsl.len⌝ : IProp GF) $$ [Hidx i v Hs Hxsl Hxs Hq']
  · iexists _, _, _
    rw [show sint.nat (W64 0) = 0 from rfl, List.take_zero, List.nil_append, List.drop_zero]
    iframe
    ipureintro
    exact ⟨by decide, Hlx.2⟩
  wp_for HI
  wp_if_destruct
  · have hjlt : sint.Z j < sint.Z xsl.len := by assumption
    have hjy : sint.nat j < ys.length := by rw [hln]; word
    have hjn : sint.nat j < xvs.length := by omega
    have hx : xvs[sint.nat j]? = some xvs[sint.nat j] := List.getElem?_eq_getElem hjn
    have hy : ys[sint.nat j]? = some ys[sint.nat j] := List.getElem?_eq_getElem hjy
    generalize xvs[sint.nat j] = x at hx
    generalize ys[sint.nat j] = y at hy
    try rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨Hj.1, hjlt⟩)]
    wp_apply wp_load_slice_index _ _ _ _ x (by omega) $$ [Hxsl] with Hxsl
    · iframe; ipureintro; exact hx
    try wp_auto
    have hsum : sint.Z (s.len + j) = sint.Z s.len + sint.Z j := by word
    wp_apply wp_Index (V := V) (S := S) (E := E) kE _ q' (DFrac.own 1) s' (s.len + j) hkE rfl rfl
      hf31 hf96 (by omega) (by omega) $$ [$Hq'] as Hq'
    try wp_auto
    icases (BigSepL2.bigSepL2_lookup_acc hx hy) $$ Hxs with ⟨⟨Hx, %hxro⟩, Hxs⟩
    have hz : (xs ++ (ys.take (sint.nat j) ++ zs.drop (sint.nat j)))[(sint.Z (s.len + j)).toNat]? =
        some (zs[sint.nat j]'(by omega)) := by
      have h : (sint.Z (s.len + j)).toNat = xs.length + sint.nat j := by
        rw [Hls.1]; word
      rw [h, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
        List.getElem?_append_right (by rw [List.length_take]; omega), List.length_take, Nat.min_eq_left (by omega),
        Nat.sub_self, List.getElem?_drop, Nat.add_zero, List.getElem?_eq_getElem (by omega)]
    ihave ⟨He, Hback⟩ := ownSlice_elem_acc (sint.Z (s.len + j)) _ s' (DFrac.own 1) _ (by omega) hz $$ Hs
    wp_apply wp_Set (V := V) (T := E) kE _ _ y x dqy hkE hi hnl hid $$ [$He $Hx] as ⟨He, Hx⟩
    · ipureintro; exact hxro
    ihave Hs := Hback $$ %y He
    ihave Hxs := Hxs $$ [Hx]
    · iframe Hx; ipureintro; exact hxro
    try wp_auto
    wp_for_post
    iframe
    have hj1 : sint.nat (j + W64 1) = sint.nat j + 1 := by word
    iexists _, _, _
    rw [show (sint.Z (s.len + j)).toNat = xs.length + sint.nat j by rw [Hls.1]; word,
      reflect.Append.set_step xs ys zs (sint.nat j) y hy (by omega), hj1]
    iframe
    ipureintro
    exact ⟨by word, by word⟩
  · have hje : sint.nat j = ys.length := by word
    try wp_auto
    rw [hje, List.take_length, List.drop_of_length_le (by omega), List.append_nil]
    iapply HΦ
    iframe

end proof

end Perennial
