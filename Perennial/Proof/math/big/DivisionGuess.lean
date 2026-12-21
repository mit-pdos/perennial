/-
Divide the high parts of a dividend window and its divisor. Reassemble
the full window with the low words unchanged and the remainder in place.
-/
module

public import Perennial.Proof.math.big.SmallDivision
public import Perennial.Proof.math.big.LeftShift

@[expose] public section

noncomputable section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

/-- Replacing the selected part of a suffix leaves its total value unchanged
apart from the replacement, provided the ignored high words were zero. -/
theorem guess_value (us rem : List w64) (k h : Nat) (hkh : k ≤ h) (hh : h ≤ us.length)
    (he : natValue (subslice k h us) = natValue (us.drop k)) :
    natValue (us.take k ++ rem ++ us.drop h) =
      natValue (us.take k) + radix k * natValue rem := by
  have hl := split_value us k (by omega)
  have hp := split_value (us.take h) k (by rw [List.length_take]; omega)
  rw [List.take_take, Nat.min_eq_left hkh, ← subslice, he, ← hl] at hp
  rw [natValue_append, zero_suffix us h hp, Int.mul_zero, Int.add_zero,
    natValue_append, List.length_take, Nat.min_eq_left (by omega)]

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

def guessFrame (F : IProp GF) (u v : GoSlice) (us vs : List w64) (dq : DFrac) (k h : w64) : IProp GF :=
  iprop(F ∗ slice.slice u w64 (W64 0) k ↦* us.take (sint.nat k) ∗
    slice.slice u w64 h u.len ↦* us.drop (sint.nat h) ∗
    slice.slice v w64 (W64 0) k ↦*{dq} vs.take (sint.nat k))

/-- The caller's stack can still be lent to Grow while the recursive
call changes either the quotient or the selected part of the dividend. -/
theorem divisionFrame.guess {s q u v : GoSlice} {F : IProp GF} {vs : List w64} {dq : DFrac}
    (hc : divisionFrame s F q u v vs dq) (us : List w64) (k h : w64)
    (hu : 0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z h ∧ sint.Z h ≤ sint.Z u.len)
    (hv : sint.Z k ≤ sint.Z v.len) (hl : us.length = sint.nat u.len) :
    divisionFrame s (guessFrame F u v us vs dq k h) q (slice.slice u w64 k h)
      (slice.slice v w64 k v.len) (vs.drop (sint.nat k)) dq := by
  intro qs mid
  unfold covers guessFrame
  iintro ⟨⟨HF, Hlo, Hhi, Hvl⟩, Hq, Hmid, Hvh⟩
  ihave %hm := ownSlice_len $$ Hmid
  have ll : (us.take (sint.nat k)).length = sint.nat k := by
    rw [List.length_take, Nat.min_eq_left (by word)]
  have lm : (us.take (sint.nat k) ++ mid).length = sint.nat h := by
    rw [List.length_append, ll, hm.1]
    change sint.nat k + sint.nat (h-k) = _
    word
  have cut := ownSlice_slice (GF := GF) k h u (DFrac.own 1)
    (us.take (sint.nat k) ++ mid ++ us.drop (sint.nat h)) hu
  rw [subslice, List.take_left' lm, List.drop_left' ll, List.drop_left' lm,
    List.append_assoc, List.take_left' ll] at cut
  have div := ownSlice_split_all (GF := GF) k v dq vs ⟨hu.1, hv⟩
  ihave Hu := cut.2 $$ [$Hlo $Hmid $Hhi]
  ihave Hv := div.2 $$ [$Hvl $Hvh]
  have borrow := hc qs (us.take (sint.nat k) ++ (mid ++ us.drop (sint.nat h)))
  unfold covers at borrow
  icases borrow $$ [$HF $Hq $Hu $Hv] with ⟨%ws, Hs, Hclose⟩
  iexists ws
  iframe Hs
  iintro Hs
  icases Hclose $$ Hs with ⟨HF, Hq, Hu, Hv⟩
  icases cut.1 $$ Hu with ⟨Hlo, Hmid, Hhi⟩
  icases div.1 $$ Hv with ⟨Hvl, Hvh⟩
  iframe



/-- Between recursive calls the stack may have moved. In the moved case
its copied prefix, rather than the caller's live slices, covers the stack. -/
theorem wp_step_after {N : Nat} (step : divisionStep (GF := GF) (hG := hG) N)
    (p : Loc) (s : GoSlice) (F : IProp GF) (q u v : GoSlice)
    (qs us vs : List w64) (dq : DFrac) (depth : w64)
    (hn : vs.length ≤ N) (hv : scaledDivisor vs) (hcap : v.cap = v.len) (hz : natValue qs = 0)
    (hr : divisionRoom vs.length qs.length (natValue us)) (hc : divisionFrame s F q u v vs dq) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗
        stackAfter p s ∗ F ∗ q ↦* qs ∗ u ↦* us ∗ v ↦*{dq} vs }}
      (App (App (App (App (Val (q @!! nat.ty @!! go!"divRecursiveStep")) (Val #p)) (Val #u))
        (Val #v)) (Val #depth))
    {{ RET #(); ∃ (out rem : List w64),
        stackAfter p s ∗ F ∗ q ↦* out ∗ u ↦* rem ∗ v ↦*{dq} vs ∗
        ⌜natValue us = natValue out * natValue vs + natValue rem ∧ natValue rem < natValue vs⌝ }} := by
  iintro %Φ ⟨#Hpkg, Hp, HF, Hq, Hu, Hv⟩ HΦ
  iunfold stackAfter at Hp
  icases Hp with (Hp | Hp)
  · wp_apply step p s F q u v qs us vs dq depth hn hv hcap hz hr hc
      $$ [$Hp $HF $Hq $Hu $Hv] as H
    iapply HΦ; iexact H
  iunfold ownStack at Hp
  icases Hp with ⟨%b, %ws, Hp, Hws, Hcap, %he⟩
  let G := iprop(b.w' ↦* ws ∗ F)
  have hc' : divisionFrame b.w' G q u v vs dq := by
    intro xs ys
    unfold covers G
    iintro ⟨⟨Hb, HF⟩, Hq, Hu, Hv⟩
    iexists ws
    iframe Hb
    iintro Hb; iframe
  ihave HG : G $$ [Hws HF]
  · unfold G; iframe
  ihave Htop : (stackTop p b.w' : IProp GF) $$ [Hp Hcap]
  · unfold stackTop; iframe
  wp_apply step p b.w' G q u v qs us vs dq depth hn hv hcap hz hr hc'
    $$ [$Htop $HG $Hq $Hu $Hv] as ⟨%out, %rem, Hp, ⟨Hws, HF⟩, Hq, Hu, Hv, %hdiv⟩
  iapply HΦ
  iexists out, rem
  iframe
  isplitl
  · unfold stackAfter
    iright
    iunfold stackTop at Hp
    icases Hp with (⟨Hp, Hcap⟩ | Hp)
    · unfold ownStack
      iexists b, ws
      iframe
      ipureintro; exact he
    rw [he]
    iexact Hp
  ipureintro; exact hdiv


/-- Both calls in divRecursiveStep divide a suffix of the window. The
loop uses a fixed upper index and the final call removes leading zeroes. -/
theorem wp_guess {N : Nat} (step : divisionStep (GF := GF) (hG := hG) N)
    (p : Loc) (s : GoSlice) (F : IProp GF) (q u v : GoSlice)
    (qs us vs : List w64) (dq : DFrac) (depth k h : w64) (B : Nat)
    (hn : 40 ≤ vs.length) (hn' : vs.length ≤ N+1) (hv : scaledDivisor vs) (hcap : v.cap = v.len)
    (hb : B = vs.length / 2) (hk : sint.nat k = B-1)
    (hu : 0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z h ∧ sint.Z h ≤ sint.Z u.len)
    (hl : qs.length = B+1) (hz : natValue qs = 0)
    (hw : natValue us < radix (vs.length+B))
    (he : natValue (subslice (sint.nat k) (sint.nat h) us) = natValue (us.drop (sint.nat k)))
    (hc : divisionFrame s F q u v vs dq) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗
        stackAfter p s ∗ F ∗ q ↦* qs ∗ u ↦* us ∗ v ↦*{dq} vs }}
      (App (App (App (App (Val (q @!! nat.ty @!! go!"divRecursiveStep")) (Val #p))
        (Val #(slice.slice u w64 k h))) (Val #(slice.slice v w64 k v.len))) (Val #depth))
    {{ RET #(); ∃ (out rem : List w64),
        stackAfter p s ∗ F ∗ q ↦* out ∗ u ↦* rem ∗ v ↦*{dq} vs ∗
        ⌜WideEstimate vs.length B (sint.nat k) (natValue us)
          (radix (sint.nat k) * natValue (vs.drop (sint.nat k)))
          (natValue (vs.take (sint.nat k))) (natValue out) (natValue rem)⌝ }} := by
  iintro %Φ ⟨#Hpkg, Hp, HF, Hq, Hu, Hv⟩ HΦ
  ihave %lu := ownSlice_len $$ Hu
  ihave %lv := ownSlice_len $$ Hv
  have hkv : sint.Z k ≤ sint.Z v.len := by word
  have hc' := hc.guess us k h hu hkv lu.1
  have hroom := divisionRoom.recursive us vs.length B (sint.nat k) (by omega) hw
  rw [← he, ← hl, ← List.length_drop] at hroom
  have hd := hv.drop (sint.nat k) (by omega)
  have hs : (vs.drop (sint.nat k)).length ≤ N := by rw [List.length_drop]; omega
  icases (ownSlice_slice k h u _ us hu).1 $$ Hu with ⟨Hlo, Hmid, Hhi⟩
  have split := ownSlice_split_all (GF := GF) k v dq vs ⟨hu.1, hkv⟩
  icases split.1 $$ Hv with ⟨Hvl, Hvh⟩
  ihave HG : (guessFrame F u v us vs dq k h) $$ [HF Hlo Hhi Hvl]
  · unfold guessFrame; iframe
  wp_apply wp_step_after step p s _ q _ _ qs _ _ dq depth hs hd (by change v.cap - k = v.len - k; rw [hcap]) hz hroom hc'
    $$ [$Hp $HG $Hq $Hmid $Hvh] as ⟨%out, %rem, Hp, HG, Hq, Hmid, Hvh, %hdiv⟩
  iunfold guessFrame at HG
  icases HG with ⟨HF, Hlo, Hhi, Hvl⟩
  ihave Hv := split.2 $$ [$Hvl $Hvh]
  ihave %lm := ownSlice_len $$ Hmid
  have ll : (us.take (sint.nat k)).length = sint.nat k := by
    rw [List.length_take, Nat.min_eq_left (by word)]
  have le : (us.take (sint.nat k)).length + rem.length = sint.nat h := by
    rw [ll, lm.1]; change sint.nat k + sint.nat (h-k) = _; word
  ihave Hu := join_window u k h _ rem _ hu ll le $$ [$Hlo $Hmid $Hhi]
  iapply HΦ
  iexists out, _
  iframe
  ipureintro
  rw [guess_value us rem _ _ (by word) (by word) he]
  rw [he] at hdiv
  exact wide_estimate us vs B _ _ _ hv hn hb hk (by word) hw (natValue_nonneg _)
    hdiv.1 ⟨natValue_nonneg _, hdiv.2⟩


/-- After allocating qhat, the enclosing quotient stays live while the
recursive call writes the temporary quotient and the shared dividend. -/
theorem divisionFrame.push {s q u v : GoSlice} {F : IProp GF} {vs : List w64} {dq : DFrac}
    (hc : divisionFrame s F q u v vs dq) (b t : GoSlice) (qs : List w64) :
    divisionFrame b (iprop(stackExtra s b t ∗ F ∗ q ↦* qs)) t u v vs dq := by
  intro ts us
  have h := covers_push s b t _ ts (hc qs us)
  unfold covers at *
  iintro ⟨⟨He, HF, Hq⟩, Ht, Hu, Hv⟩
  icases h $$ [$He $HF $Hq $Hu $Hv $Ht] with ⟨%ws, Hs, Hback⟩
  iexists ws
  iframe Hs
  iintro Hs
  icases Hback $$ Hs with ⟨He, ⟨HF, Hq, Hu, Hv⟩, Ht⟩
  iframe

theorem divisionFrame.suffix {s q u v : GoSlice} {F : IProp GF} {vs : List w64} {dq : DFrac}
    (hc : divisionFrame s F q u v vs dq) (k : w64) (lo : List w64)
    (hk : 0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z u.len) (hl : lo.length = sint.nat k) :
    divisionFrame s (iprop(F ∗ slice.slice u w64 (W64 0) k ↦* lo))
      q (slice.slice u w64 k u.len) v vs dq := by
  intro qs us
  have h := hc qs (lo ++ us)
  have cut := ownSlice_split_all (GF := GF) k u (DFrac.own 1) (lo ++ us) hk
  rw [List.take_left' hl, List.drop_left' hl] at cut
  unfold covers at *
  iintro ⟨⟨HF, Hlo⟩, Hq, Hhi, Hv⟩
  ihave Hu := cut.2 $$ [$Hlo $Hhi]
  icases h $$ [$HF $Hq $Hu $Hv] with ⟨%ws, Hs, Hback⟩
  iexists ws
  iframe Hs
  iintro Hs
  icases Hback $$ Hs with ⟨HF, Hq, Hu, Hv⟩
  icases cut.1 $$ Hu with ⟨Hlo, Hhi⟩
  iframe

/-- Expose the normalized suffix from the final recursive call as a
window of the original dividend, including the case of an empty suffix. -/
theorem wp_norm_suffix (wp_norm : nat.norm.spec (GF := GF) (hG := hG))
    (u : GoSlice) (us : List w64) (k : w64) (hk : 0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z u.len) :
    {{ (u ↦* us : IProp GF) }}
      (App (Val (slice.slice u w64 k u.len @!! nat.ty @!! go!"norm")) (Val #()))
    {{ (a : GoSlice), RET #a; u ↦* us ∗
        ⌜a = slice.slice u w64 k (k+a.len) ∧ sint.Z k ≤ sint.Z (k+a.len) ∧
          sint.Z (k+a.len) ≤ sint.Z u.len ∧
          natValue (subslice (sint.nat k) (sint.nat (k+a.len)) us) = natValue (us.drop (sint.nat k))⌝ }} := by
  iintro %Φ Hu HΦ
  have cut := ownSlice_split_all (GF := GF) k u (DFrac.own 1) us hk
  icases cut.1 $$ Hu with ⟨Hlo, Hhi⟩
  wp_apply wp_norm _ _ _ $$ Hhi as %a ⟨Hhi, %ha⟩
  ihave Hu := cut.2 $$ [$Hlo $Hhi]
  iapply HΦ
  iframe
  ipureintro
  obtain ⟨he, h0, hl, _, hv⟩ := ha
  change sint.Z a.len ≤ sint.Z (u.len-k) at hl
  rw [slice_slice _ _ _ _ _ (by word), show k + W64 0 = k by word] at he
  refine ⟨he, by word, by word, ?_⟩
  rw [subslice, List.drop_take, show sint.nat (k+a.len) - sint.nat k = sint.nat a.len by word]
  exact hv

end Perennial.math.big
