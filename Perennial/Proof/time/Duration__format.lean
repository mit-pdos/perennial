/-
The proof of `time.Duration.format`: the text is built from its end in the 32-byte buffer (`time.bufAt`), each
unit in front of the ones written.
-/
module

public import Perennial.Spec.time.Duration__format
public import Perennial.Spec.time.fmtInt
public import Perennial.Spec.time.fmtFrac

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : time.Assumptions]

/-- The 32 bytes at `buf`, with the text `T` written at their end, from the index `w` on. -/
def time.bufAt (buf : Loc) (w : w64) (T : GoString) : IProp GF :=
  iprop(∃ ys : List w8, slice.mk buf (W64 32) (W64 32) ↦* ys ∗
    ⌜ys.length = 32 ∧ sint.Z w = 32 - (T.length : Int) ∧ ys.drop (sint.nat w) = T⌝)

theorem time.bufAt_idx (buf : Loc) (w : w64) (T : GoString) :
    (time.bufAt buf w T : IProp GF) ⊢ ⌜sint.Z w = 32 - (T.length : Int)⌝ := by
  unfold time.bufAt
  iintro ⟨%ys, -, %hl, %hw, -⟩
  ipureintro; exact hw

/-- A byte written in front of the text. -/
theorem time.wp_store_front (buf : Loc) (w : w64) (T : GoString) (c : w8) (hT : T.length < 32) :
    {{ (time.bufAt buf w T : IProp GF) }}
      (App (Val (GoInstruction (GoStore go.byte))) (Val (PairV #(arrayIndexRef w8 (sint.Z (w - W64 1)) buf) #c)))
    {{ RET #(); time.bufAt buf (w - W64 1) (c :: T) }} := by
  iintro %Φ Hb HΦ
  unfold time.bufAt
  icases Hb with ⟨%ys, Hb, %hl, %hw, %hT'⟩
  have hi : 0 ≤ sint.Z (w - W64 1) ∧ sint.Z (w - W64 1) < 32 := by constructor <;> word
  have hin : (sint.Z (w - W64 1)).toNat < ys.length := by rw [hl]; omega
  obtain ⟨v0, hv0⟩ : ∃ v, ys[(sint.Z (w - W64 1)).toNat]? = some v := ⟨_, List.getElem?_eq_getElem hin⟩
  icases ownSlice_elem_acc (V := w8) (sint.Z (w - W64 1)) v0 _ _ _ hi.1 hv0 $$ Hb with ⟨H0, Hb⟩
  rw [show arrayIndexRef w8 (sint.Z (w - W64 1)) buf =
    sliceIndexRef w8 (sint.Z (w - W64 1)) (slice.mk buf (W64 32) (W64 32)) from rfl]
  iapply (IntoValTyped.wp_store (t := go.byte) _ v0 c) $$ H0
  inext
  iintro H0
  ihave Hb := Hb $$ H0
  iapply HΦ
  iexists _
  iframe Hb
  ipureintro
  refine ⟨by simp [hl], by rw [List.length_cons]; word, ?_⟩
  rw [time.drop_set_pred _ hin, show (sint.Z (w - W64 1)).toNat + 1 = sint.nat w by word, hT']

/-- The part `buf[:w]` before the text, given to a callee that writes a text `S` at its end, and joined back. -/
theorem time.bufAt_split (buf : Loc) (w : w64) (T : GoString) (hT : T.length ≤ 32) :
    (time.bufAt buf w T : IProp GF) ⊢ ∃ xs : List w8, ⌜(xs.length : Int) = sint.Z w⌝ ∗
      slice.slice (slice.mk buf (W64 32) (W64 32)) w8 (W64 0) w ↦* xs ∗
      (∀ (zs : List w8) (nw : w64) (S : GoString),
        ⌜zs.length = xs.length ∧ sint.Z nw = xs.length - (S.length : Int) ∧ S.length ≤ xs.length ∧ zs.drop (sint.nat nw) = S⌝ -∗
        slice.slice (slice.mk buf (W64 32) (W64 32)) w8 (W64 0) w ↦* zs -∗ time.bufAt buf nw (S ++ T)) := by
  unfold time.bufAt
  iintro ⟨%ys, Hb, %hl, %hw, %hT'⟩
  have hb : 0 ≤ sint.Z w ∧ sint.Z w ≤ sint.Z (slice.mk buf (W64 32) (W64 32)).len :=
    ⟨by omega, by show sint.Z w ≤ sint.Z (W64 32); rw [show sint.Z (W64 32) = 32 from rfl]; omega⟩
  ihave ⟨Hpre, Hsuf⟩ := (ownSlice_split_all (V := w8) w (slice.mk buf (W64 32) (W64 32)) _ ys hb).1 $$ Hb
  have hwn : (sint.nat w : Int) = sint.Z w := by word
  have hxl : (ys.take (sint.nat w)).length = sint.nat w := by rw [List.length_take]; omega
  iexists ys.take (sint.nat w)
  iframe Hpre
  isplitr
  · ipureintro; rw [hxl, hwn]
  iintro %zs %nw %S ⟨%hz, %hnw, %hS, %hzS⟩ Hz
  rw [hxl] at hz hnw hS
  have hnn : (sint.nat nw : Int) = sint.Z nw := by word
  iexists (zs ++ ys.drop (sint.nat w))
  isplitl
  · iapply (ownSlice_split_all (V := w8) w (slice.mk buf (W64 32) (W64 32)) _ _ hb).2
    rw [List.take_left' hz, List.drop_left' hz]
    iframe
  · ipureintro
    refine ⟨by rw [List.length_append, hz, List.length_drop, hl]; omega, by rw [List.length_append]; omega, ?_⟩
    rw [List.drop_append_of_le_length (by omega), hzS, hT']

theorem time.wp_fmtFrac_buf (wp_fmtFrac : time.fmtFrac.spec (GF := GF) (hG := hG)) (buf : Loc) (w v prec : w64) (T : GoString)
    (hT : sint.nat prec + T.length < 32) (hp : 0 ≤ sint.Z prec) :
    {{ (time.bufAt buf w T : IProp GF) }}
      (App (App (App (Val (@! time.fmtFrac))
        (Val #(slice.mk (arrayIndexRef w8 (sint.Z (W64 0)) buf) (w - W64 0) (W64 32 - W64 0))))
        (Val #v)) (Val #prec))
    {{ (nw nv : w64), RET (PairV #nw #nv); time.bufAt buf nw (time.fracText (uint.nat v) (sint.nat prec) ++ T) ∗
        ⌜uint.nat nv = uint.nat v / 10 ^ sint.nat prec⌝ }} := by
  iintro %Φ Hb HΦ
  ihave %hw := time.bufAt_idx buf w T $$ Hb
  icases time.bufAt_split buf w T (by omega) $$ Hb with ⟨%xs, %hx, Hpre, Hback⟩
  rw [show slice.mk (arrayIndexRef w8 (sint.Z (W64 0)) buf) (w - W64 0) (W64 32 - W64 0) =
    slice.slice (slice.mk buf (W64 32) (W64 32)) w8 (W64 0) w from rfl]
  have hpn : (sint.nat prec : Int) = sint.Z prec := by word
  iapply wp_fmtFrac _ xs v prec hp (by omega) $$ Hpre
  inext
  iintro %nw %nv %ys ⟨Hy, %h1, %h2, %h3, %h4⟩
  iapply HΦ
  have := time.fracText_length (uint.nat v) (sint.nat prec)
  isplitl
  · iapply Hback $$ [] Hy
    ipureintro; exact ⟨h1, h2, by omega, h3⟩
  · ipureintro; exact h4

theorem time.wp_fmtInt_buf (wp_fmtInt : time.fmtInt.spec (GF := GF) (hG := hG)) (buf : Loc) (w v : w64) (T : GoString)
    (hT : (time.natText (uint.nat v)).length + T.length ≤ 32) :
    {{ (time.bufAt buf w T : IProp GF) }}
      (App (App (Val (@! time.fmtInt))
        (Val #(slice.mk (arrayIndexRef w8 (sint.Z (W64 0)) buf) (w - W64 0) (W64 32 - W64 0))))
        (Val #v))
    {{ (nw : w64), RET #nw; time.bufAt buf nw (time.natText (uint.nat v) ++ T) }} := by
  iintro %Φ Hb HΦ
  ihave %hw := time.bufAt_idx buf w T $$ Hb
  icases time.bufAt_split buf w T (by omega) $$ Hb with ⟨%xs, %hx, Hpre, Hback⟩
  rw [show slice.mk (arrayIndexRef w8 (sint.Z (W64 0)) buf) (w - W64 0) (W64 32 - W64 0) =
    slice.slice (slice.mk buf (W64 32) (W64 32)) w8 (W64 0) w from rfl]
  iapply wp_fmtInt _ xs v (by omega) $$ Hpre
  inext
  iintro %nw %ys ⟨Hy, %h1, %h2, %h3⟩
  iapply HΦ
  iapply Hback $$ [] Hy
  ipureintro; exact ⟨h1, h2, by omega, h3⟩

/-- The text finished: what `format` promises. -/
theorem time.bufAt_done (buf : Loc) (w : w64) (T : GoString) (hT : T.length ≤ 32) :
    (time.bufAt buf w T : IProp GF) ⊢ ∃ ys : List w8, slice.mk buf (W64 32) (W64 32) ↦* ys ∗
      ⌜ys.length = 32 ∧ 0 ≤ sint.Z w ∧ sint.Z w ≤ 32 ∧ ys.drop (sint.nat w) = T⌝ := by
  unfold time.bufAt
  iintro ⟨%ys, Hb, %hl, %hw, %hT'⟩
  iexists ys
  iframe Hb
  ipureintro
  exact ⟨hl, by omega, by omega, hT'⟩

theorem time.Duration.format.wp_proof (wp_fmtFrac : time.fmtFrac.spec (GF := GF) (hG := hG))
    (wp_fmtInt : time.fmtInt.spec (GF := GF) (hG := hG)) : time.Duration.format.spec (GF := GF) (hG := hG) := by
  intro d buf xs hxs
  haveI : go.NotInterface go.int64 := ⟨by simp [go.int64]⟩
  wp_start as Hb
  wp_auto
  ihave Hb : time.bufAt buf (W64 32) [] $$ [Hb]
  · unfold time.bufAt
    iexists xs
    iframe Hb
    ipureintro
    exact ⟨hxs, rfl, List.drop_eq_nil_of_le (by rw [hxs]; decide)⟩
  wp_join iprop(∃ U : w64, "u" ∷ u_ptr ↦ U ∗ "%HU" ∷ ⌜uint.nat U = (sint.Z d).natAbs⌝) with [u] as ⟨%U, u, %HU⟩
  · iexists (-d)
    iframe
    ipureintro
    have : sint.Z (W64 0) = 0 := rfl
    word
  · iexists d
    iframe
    ipureintro
    have : sint.Z (W64 0) = 0 := rfl
    word
  have hU63 : uint.nat U ≤ 2 ^ 63 := by rw [HU]; word
  have hds : time.durationString (sint.Z d) =
      if sint.Z d < sint.Z (W64 0) then W8 45 :: time.durationText (uint.nat U) else time.durationText (uint.nat U) := by
    unfold time.durationString; rw [HU]; rfl
  have hlen := time.durationText_length_le hU63
  wp_if_destruct
  · -- `u < Second`: `s` and a smaller unit
    have hUs : uint.nat U < 1000000000 := by
      have : uint.Z (W64 1000000000) = 1000000000 := rfl
      word
    wp_apply time.wp_store_front buf (W64 32) [] _ (by decide) $$ Hb as Hb
    by_cases hU0 : U = W64 0
    · -- `0s`
      subst hU0
      have hd0 : ¬ sint.Z d < sint.Z (W64 0) := by
        have h0 : (sint.Z d).natAbs = 0 := HU.symm
        have : sint.Z (W64 0) = 0 := rfl
        omega
      wp_if_destruct
      · wp_apply time.wp_store_front buf _ _ _ (by decide) $$ Hb as Hb
        icases time.bufAt_done buf _ _ (by decide) $$ Hb with ⟨%ys, Hb, %hys⟩
        iapply HΦ
        iframe Hb
        ipureintro
        rw [hds, ite_eq_right hd0]
        exact hys
      · exfalso; exact Hif (by decide)
    have hUn0 : uint.nat U ≠ 0 := by
      intro h; exact hU0 (by word)
    wp_join iprop(∃ (w p : w64) (T : GoString), "u" ∷ u_ptr ↦ U ∗ "buf" ∷ buf_ptr ↦ buf ∗
        "w" ∷ w_ptr ↦ w ∗ "prec" ∷ prec_ptr ↦ p ∗ "Hb" ∷ time.bufAt buf w T ∗
        "%Hj" ∷ ⌜T.length ≤ 3 ∧ 0 ≤ sint.Z p ∧ sint.Z p ≤ 6 ∧ uint.nat U / 10 ^ sint.nat p < 1000 ∧
          time.durationText (uint.nat U) = time.natText (uint.nat U / 10 ^ sint.nat p) ++ (time.fracText (uint.nat U) (sint.nat p) ++ T)⌝)
      with [u buf w prec Hb] as ⟨%w, %p, %T, u, buf, w, prec, Hb, %Hj⟩
    · exfalso; exact hU0 (of_decide_eq_true Hif.symm)
    · have k3 : uint.Z (W64 1000) = 1000 := rfl
      have k6 : uint.Z (W64 1000000) = 1000000 := rfl
      wp_if_destruct
      · -- nanoseconds
        have h3 : uint.nat U < 1000 := by have := of_decide_eq_true Hif.symm; word
        wp_apply time.wp_store_front buf _ _ _ (by decide) $$ Hb as Hb
        wp_join_done
        iexists _, (W64 0), _
        iframe
        ipureintro
        refine ⟨by decide, by decide, by decide, by rw [show sint.nat (W64 0) = 0 from rfl]; omega, ?_⟩
        unfold time.durationText
        rw [ite_eq_right hUn0, ite_eq_left h3, show sint.nat (W64 0) = 0 from rfl, Nat.pow_zero, Nat.div_one]
        rfl
      · have h3 : ¬ uint.nat U < 1000 := by
          intro h; exact Hif (decide_eq_true (by word)).symm
        wp_if_destruct
        · -- microseconds: `µ` (two bytes) at `w - 1`
          have h6 : uint.nat U < 1000000 := by have := of_decide_eq_true Hif.symm; word
          unfold time.bufAt
          icases Hb with ⟨%ys, Hb, %hl, %hw, %hT⟩
          have h31 : sint.nat (W64 32 - W64 1) = 31 := by decide
          rw [h31] at hT
          wp_apply wp_string_to_bytes as %sl ⟨Hsl, -⟩
          have h29 : sint.nat (W64 32 - W64 1 - W64 1 - W64 1) = 29 := by decide
          have hb29 : 0 ≤ sint.Z (W64 32 - W64 1 - W64 1 - W64 1) ∧
              sint.Z (W64 32 - W64 1 - W64 1 - W64 1) ≤ sint.Z (slice.mk buf (W64 32) (W64 32)).len :=
            ⟨by decide, by show sint.Z (W64 32 - W64 1 - W64 1 - W64 1) ≤ sint.Z (W64 32); decide⟩
          ihave ⟨Hpre, Hsuf⟩ := (ownSlice_split_all (V := w8) (W64 32 - W64 1 - W64 1 - W64 1)
            (slice.mk buf (W64 32) (W64 32)) _ _ hb29).1 $$ Hb
          rw [show slice.mk (arrayIndexRef w8 (sint.Z (W64 32 - W64 1 - W64 1 - W64 1)) buf)
              (W64 32 - (W64 32 - W64 1 - W64 1 - W64 1)) (W64 32 - (W64 32 - W64 1 - W64 1 - W64 1)) =
            slice.slice (slice.mk buf (W64 32) (W64 32)) w8 (W64 32 - W64 1 - W64 1 - W64 1)
              (slice.mk buf (W64 32) (W64 32)).len from rfl]
          wp_apply wp_slice_copy _ _ sl _ (DFrac.own 1) $$ [$Hsuf $Hsl] as %n ⟨%Hn, Hsuf, Hsl⟩
          wp_join_done
          have htl : (ys.take (sint.nat (W64 32 - W64 1 - W64 1 - W64 1))).length = sint.nat (W64 32 - W64 1 - W64 1 - W64 1) := by
            rw [List.length_take, hl, h29]; decide
          iexists (W64 32 - W64 1 - W64 1 - W64 1), (W64 3), [W8 194, W8 181, W8 115]
          iframe
          isplitl [Hpre Hsuf]
          · iexists (ys.take (sint.nat (W64 32 - W64 1 - W64 1 - W64 1)) ++ _)
            isplitl
            · iapply (ownSlice_split_all (V := w8) (W64 32 - W64 1 - W64 1 - W64 1) (slice.mk buf (W64 32) (W64 32)) _ _ hb29).2
              rw [List.take_left' htl, List.drop_left' htl]
              iframe
            · ipureintro
              rw [List.length_append, htl, List.drop_left' htl, h29, List.drop_drop, List.length_drop, hl]
              change 29 + (List.take 3 [194#8, 181#8] ++ ys.drop 31).length = 32 ∧ _ ∧ List.take 3 [194#8, 181#8] ++ ys.drop 31 = _
              rw [hT]
              exact ⟨rfl, by decide, rfl⟩
          · ipureintro
            refine ⟨by decide, by decide, by decide, by rw [show sint.nat (W64 3) = 3 from rfl]; omega, ?_⟩
            unfold time.durationText
            rw [ite_eq_right hUn0, ite_eq_right h3, ite_eq_left h6]
            rfl
        · -- milliseconds
          have h6 : ¬ uint.nat U < 1000000 := by
            intro h; exact Hif (decide_eq_true (by word)).symm
          wp_apply time.wp_store_front buf _ _ _ (by decide) $$ Hb as Hb
          wp_join_done
          iexists _, (W64 6), _
          iframe
          ipureintro
          refine ⟨by decide, by decide, by decide, by rw [show sint.nat (W64 6) = 6 from rfl]; omega, ?_⟩
          unfold time.durationText
          rw [ite_eq_right hUn0, ite_eq_right h3, ite_eq_right h6, ite_eq_left hUs]
          rfl
    -- the fraction and the integer part
    obtain ⟨hT, hp0, hp6, hq, htext⟩ := Hj
    have hf := time.fracText_length (uint.nat U) (sint.nat p)
    have hn := time.natText_length_le (n := uint.nat U / 10 ^ sint.nat p) (k := 2) (by omega) (by omega)
    have hpn : (sint.nat p : Int) = sint.Z p := by word
    ihave %hw0 := time.bufAt_idx buf w T $$ Hb
    rw [ite_eq_left ⟨by decide, by word, by word⟩]
    wp_auto
    wp_apply time.wp_fmtFrac_buf wp_fmtFrac buf w U p T (by omega) hp0 $$ Hb as %nw %nv ⟨Hb, %hnv⟩
    ihave %hw1 := time.bufAt_idx buf nw _ $$ Hb
    rw [List.length_append] at hw1
    rw [ite_eq_left ⟨by decide, by word, by word⟩]
    wp_auto
    wp_apply time.wp_fmtInt_buf wp_fmtInt buf nw nv _ (by rw [hnv, List.length_append]; omega) $$ Hb as %nw2 Hb
    rw [hnv]
    ihave %hw2 := time.bufAt_idx buf nw2 _ $$ Hb
    rw [← htext] at hw2
    wp_if_destruct
    · rw [ite_eq_left (by constructor <;> word)]
      wp_apply time.wp_store_front buf _ _ _ (by rw [← htext]; omega) $$ Hb as Hb
      icases time.bufAt_done buf _ _ (by rw [List.length_cons, ← htext]; omega) $$ Hb with ⟨%ys, Hb, %hys⟩
      iapply HΦ
      iframe Hb
      ipureintro
      rw [hds, ite_eq_left Hif, htext]
      exact hys
    · icases time.bufAt_done buf _ _ (by rw [← htext]; omega) $$ Hb with ⟨%ys, Hb, %hys⟩
      iapply HΦ
      iframe Hb
      ipureintro
      rw [hds, ite_eq_right Hif, htext]
      exact hys
  · -- `u ≥ Second`: `s`, the fraction, seconds, minutes, hours
    have hUs : ¬ uint.nat U < 1000000000 := by
      have : uint.Z (W64 1000000000) = 1000000000 := rfl
      word
    wp_apply time.wp_store_front buf (W64 32) [] _ (by decide) $$ Hb as Hb
    have hf := time.fracText_length (uint.nat U) 9
    have h9 : sint.nat (W64 9) = 9 := rfl
    have hz : uint.Z (W64 0) = 0 := rfl
    wp_apply time.wp_fmtFrac_buf wp_fmtFrac buf _ U (W64 9) _ (by decide) (by decide) $$ Hb as %nw %nv ⟨Hb, %hnv⟩
    rw [h9] at hnv
    have hS : uint.nat nv = uint.nat U / 1000000000 := hnv
    ihave %hw1 := time.bufAt_idx buf nw _ $$ Hb
    rw [List.length_append, List.length_singleton] at hw1
    rw [ite_eq_left ⟨by decide, by word, by word⟩]
    wp_auto
    have e1 : uint.nat (nv % W64 60) = uint.nat U / 1000000000 % 60 := by rw [← hS]; word
    have l1 := time.natText_length_le (n := uint.nat U / 1000000000 % 60) (k := 1) (by omega) (by omega)
    wp_apply time.wp_fmtInt_buf wp_fmtInt buf nw (nv % W64 60) _
      (by rw [e1, List.length_append, List.length_singleton]; omega) $$ Hb as %nw2 Hb
    rw [e1]
    ihave %hw2 := time.bufAt_idx buf nw2 _ $$ Hb
    rw [List.length_append, List.length_append, List.length_singleton] at hw2
    wp_join iprop(∃ (w uc : w64) (T : GoString), "u" ∷ u_ptr ↦ uc ∗ "buf" ∷ buf_ptr ↦ buf ∗
        "w" ∷ w_ptr ↦ w ∗ "Hb" ∷ time.bufAt buf w T ∗ "%htext" ∷ ⌜time.durationText (uint.nat U) = T⌝)
      with [u buf w Hb] as ⟨%w, %uc, %T, u, buf, w, Hb, %htext⟩
    · -- minutes
      have hm : ¬ uint.nat U / 1000000000 < 60 := by rw [← hS]; word
      rw [ite_eq_left ⟨by word, by word⟩]
      wp_apply time.wp_store_front buf nw2 _ _ (by rw [List.length_append, List.length_append, List.length_singleton]; omega) $$ Hb as Hb
      rw [ite_eq_left ⟨by decide, by word, by word⟩]
      wp_auto
      have e2 : uint.nat (nv / W64 60 % W64 60) = uint.nat U / 1000000000 / 60 % 60 := by rw [← hS]; word
      have l2 := time.natText_length_le (n := uint.nat U / 1000000000 / 60 % 60) (k := 1) (by omega) (by omega)
      wp_apply time.wp_fmtInt_buf wp_fmtInt buf _ (nv / W64 60 % W64 60) _
        (by rw [e2, List.length_cons, List.length_append, List.length_append, List.length_singleton]; omega) $$ Hb as %nw3 Hb
      rw [e2]
      ihave %hw3 := time.bufAt_idx buf nw3 _ $$ Hb
      rw [List.length_append, List.length_cons, List.length_append, List.length_append, List.length_singleton] at hw3
      wp_if_destruct
      · -- hours
        have hh : ¬ uint.nat U / 1000000000 < 3600 := by rw [← hS]; word
        have l3 := time.natText_length_le (n := uint.nat U / 1000000000 / 3600) (k := 6) (by omega) (by omega)
        have e3 : uint.nat (nv / W64 60 / W64 60) = uint.nat U / 1000000000 / 3600 := by rw [← hS]; word
        rw [ite_eq_left ⟨by word, by word⟩]
        wp_apply time.wp_store_front buf nw3 _ _
          (by rw [List.length_append, List.length_cons, List.length_append, List.length_append, List.length_singleton]; omega) $$ Hb as Hb
        rw [ite_eq_left ⟨by decide, by word, by word⟩]
        wp_auto
        wp_apply time.wp_fmtInt_buf wp_fmtInt buf _ (nv / W64 60 / W64 60) _
          (by rw [e3, List.length_cons, List.length_append, List.length_cons, List.length_append, List.length_append, List.length_singleton]; omega)
          $$ Hb as %nw4 Hb
        rw [e3]
        wp_join_done
        iexists nw4, _, _
        iframe
        ipureintro
        unfold time.durationText
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right hUs]
        dsimp only
        rw [ite_eq_right hm, ite_eq_right hh]
        rfl
      · have hh : uint.nat U / 1000000000 < 3600 := by rw [← hS]; word
        wp_join_done
        iexists nw3, _, _
        iframe
        ipureintro
        unfold time.durationText
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right hUs]
        dsimp only
        rw [ite_eq_right hm, ite_eq_left hh, Nat.mod_eq_of_lt (a := uint.nat U / 1000000000 / 60) (by omega)]
        rfl
    · have hm : uint.nat U / 1000000000 < 60 := by rw [← hS]; word
      iexists nw2, _, _
      iframe
      ipureintro
      unfold time.durationText
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right hUs]
      dsimp only
      rw [ite_eq_left hm]
      rfl
    subst htext
    have htext := rfl (a := time.durationText (uint.nat U))
    ihave %hw2 := time.bufAt_idx buf w _ $$ Hb
    wp_if_destruct
    · rw [ite_eq_left (by constructor <;> word)]
      wp_apply time.wp_store_front buf _ _ _ (by rw [← htext]; omega) $$ Hb as Hb
      icases time.bufAt_done buf _ _ (by rw [List.length_cons, ← htext]; omega) $$ Hb with ⟨%ys, Hb, %hys⟩
      iapply HΦ
      iframe Hb
      ipureintro
      rw [hds, ite_eq_left Hif, htext]
      exact hys
    · icases time.bufAt_done buf _ _ (by rw [← htext]; omega) $$ Hb with ⟨%ys, Hb, %hys⟩
      iapply HΦ
      iframe Hb
      ipureintro
      rw [hds, ite_eq_right Hif, htext]
      exact hys

end proof

end Perennial
