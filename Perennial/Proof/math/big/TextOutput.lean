/- Int text methods over the magnitude conversion contract. -/
module

public import Perennial.Proof.math.big.OptionalInt
public import Perennial.Proof.math.big.Radix

@[expose] public section

noncomputable section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : math.big.Assumptions]

def receiverText (p : Loc) (x : Int) (base : Nat) : List w8 :=
  if p = null then go!"<nil>" else radixText base x

abbrev magnitudeTextAt (m : Nat) (base : w64) : Prop :=
  ∀ (s : GoSlice) (ws : List w64) (dq : DFrac) (neg : Bool),
    (natValue ws).natAbs = m → natNormalized ws → 2 ≤ sint.Z base → sint.Z base ≤ 62 →
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ s ↦*{dq} ws }}
      (App (App (Val (s @!! nat.ty @!! go!"itoa")) (Val #neg)) (Val #base))
    {{ (b : GoSlice), RET #b; s ↦*{dq} ws ∗
        b ↦* radixText (sint.nat base) (if neg then -natValue ws else natValue ws) ∗
        ownSliceCap w8 b (DFrac.own 1) }}

abbrev magnitudeText (m : Nat) : Prop :=
  ∀ base, magnitudeTextAt (GF := GF) (hG := hG) m base

theorem wp_text
    (p : Loc) (x : Int) (base : w64)
    (itoa : magnitudeTextAt (GF := GF) (hG := hG) x.natAbs base)
    (valid : p ≠ null → 2 ≤ sint.Z base ∧ sint.Z base ≤ 62) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ optionalInt p x }}
      (App (Val (p @!! go.GoType.PointerType Int'.ty @!! go!"Text")) (Val #base))
    {{ RET #(receiverText p x (sint.nat base)); optionalInt p x }} := by
  wp_start as H
  wp_auto
  wp_if_destruct
  · simp only [receiverText,↓reduceIte]; iapply HΦ; iframe
  simp only [optionalInt,receiverText,Hif,↓reduceIte]
  iunfold ownInt at H
  icases H with ⟨%a,%ws,Hp,Hs,Hc,%hx,%hn⟩
  wp_auto
  wp_method_call
  wp_auto
  wp_apply itoa a.abs' ws (DFrac.own 1) a.neg' (by rw [hx]; split <;> simp) hn.1 (valid Hif).1 (valid Hif).2
    $$ [$Hs] as %b ⟨Hs,Hb,-⟩
  rw [← hx]
  wp_apply wp_bytes_to_string $$ [$Hb] as -
  iapply HΦ
  unfold ownInt; iexists a,ws; iframe; ipureintro; exact ⟨hx,hn⟩

abbrev decimalText (m : Nat) : Prop :=
  magnitudeTextAt (GF := GF) (hG := hG) m (W64 10)

theorem wp_string (p : Loc) (x : Int) (itoa : decimalText (GF := GF) (hG := hG) x.natAbs) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ optionalInt p x }}
      (App (Val (p @!! go.GoType.PointerType Int'.ty @!! go!"String")) (Val #()))
    {{ RET #(receiverText p x 10); optionalInt p x }} := by
  wp_start as H
  wp_auto
  wp_apply wp_text p x (W64 10) itoa (fun _ => by decide) $$ [$H] as H
  iapply HΦ; iframe

theorem wp_append
    (p : Loc) (x : Int) (base : w64)
    (itoa : magnitudeTextAt (GF := GF) (hG := hG) x.natAbs base)
    (buf : GoSlice) (bs : List w8)
    (valid : p ≠ null → 2 ≤ sint.Z base ∧ sint.Z base ≤ 62) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ optionalInt p x ∗
        buf ↦* bs ∗ ownSliceCap w8 buf (DFrac.own 1) }}
      (App (App (Val (p @!! go.GoType.PointerType Int'.ty @!! go!"Append")) (Val #buf)) (Val #base))
    {{ (r : GoSlice), RET #r; optionalInt p x ∗
        r ↦* (bs ++ receiverText p x (sint.nat base)) ∗ ownSliceCap w8 r (DFrac.own 1) }} := by
  wp_start as ⟨H,Hbuf,Hcap⟩
  wp_auto
  wp_if_destruct
  · wp_apply wp_string_to_bytes as %sl ⟨Hsl,-⟩
    wp_apply wp_slice_append (V := w8) buf bs sl _ (DFrac.own 1)
      $$ [$Hbuf $Hcap $Hsl] as %r ⟨Hr,Hrc,-⟩
    simp only [receiverText,↓reduceIte]
    iapply HΦ; iframe
  simp only [optionalInt,receiverText,Hif,↓reduceIte]
  iunfold ownInt at H
  icases H with ⟨%a,%ws,Hp,Hs,Hc,%hx,%hn⟩
  wp_auto
  wp_method_call
  wp_auto
  wp_apply itoa a.abs' ws (DFrac.own 1) a.neg' (by rw [hx]; split <;> simp) hn.1 (valid Hif).1 (valid Hif).2
    $$ [$Hs] as %b ⟨Hs,Hb,-⟩
  rw [← hx]
  wp_apply wp_slice_append (V := w8) buf bs b _ (DFrac.own 1)
    $$ [$Hbuf $Hcap $Hb] as %r ⟨Hr,Hrc,-⟩
  iapply HΦ; iframe
  unfold ownInt; iexists a,ws; iframe; ipureintro; exact ⟨hx,hn⟩

theorem wp_appendText
    (p : Loc) (x : Int) (itoa : decimalText (GF := GF) (hG := hG) x.natAbs) (buf : GoSlice) (bs : List w8) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ optionalInt p x ∗
        buf ↦* bs ∗ ownSliceCap w8 buf (DFrac.own 1) }}
      (App (Val (p @!! go.GoType.PointerType Int'.ty @!! go!"AppendText")) (Val #buf))
    {{ (r : GoSlice), RET (PairV #r #interface.nil); optionalInt p x ∗
        r ↦* (bs ++ receiverText p x 10) ∗ ownSliceCap w8 r (DFrac.own 1) }} := by
  wp_start as ⟨H,Hbuf,Hcap⟩
  wp_auto
  wp_apply wp_append p x (W64 10) itoa buf bs (fun _ => by decide)
    $$ [$H $Hbuf $Hcap] as %r ⟨H,Hr,Hrc⟩
  iapply HΦ; iframe

theorem wp_marshalText (p : Loc) (x : Int) (itoa : decimalText (GF := GF) (hG := hG) x.natAbs) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ optionalInt p x }}
      (App (Val (p @!! go.GoType.PointerType Int'.ty @!! go!"MarshalText")) (Val #()))
    {{ (r : GoSlice), RET (PairV #r #interface.nil); optionalInt p x ∗
        r ↦* receiverText p x 10 ∗ ownSliceCap w8 r (DFrac.own 1) }} := by
  wp_start as H
  wp_auto
  wp_apply wp_appendText p x itoa slice.nil [] $$ [H] as %r ⟨H,Hr,Hrc⟩
  · iframe; isplitr; · iapply ownSlice_nil
    iapply ownSliceCap_nil
  rw [List.nil_append]
  iapply HΦ; iframe

theorem wp_marshalJSON (p : Loc) (x : Int) (itoa : decimalText (GF := GF) (hG := hG) x.natAbs) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ optionalInt p x }}
      (App (Val (p @!! go.GoType.PointerType Int'.ty @!! go!"MarshalJSON")) (Val #()))
    {{ (r : GoSlice), RET (PairV #r #interface.nil); optionalInt p x ∗
        r ↦* (if p = null then go!"null" else radixText 10 x) ∗ ownSliceCap w8 r (DFrac.own 1) }} := by
  wp_start as H
  wp_auto
  wp_if_destruct
  · wp_apply wp_string_to_bytes as %r ⟨Hr,Hrc⟩
    iapply HΦ; iframe
  simp only [optionalInt,Hif,↓reduceIte]
  iunfold ownInt at H
  icases H with ⟨%a,%ws,Hp,Hs,Hc,%hx,%hn⟩
  wp_auto
  wp_method_call
  wp_auto
  wp_apply itoa a.abs' ws (DFrac.own 1) a.neg' (by rw [hx]; split <;> simp) hn.1 (by decide) (by decide)
    $$ [$Hs] as %b ⟨Hs,Hb,Hbc⟩
  rw [← hx]
  iapply HΦ; iframe
  unfold ownInt; iexists a,ws; iframe; ipureintro; exact ⟨hx,hn⟩

end Perennial.math.big
