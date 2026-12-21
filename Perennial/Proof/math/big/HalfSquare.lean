/- Recursive squares of the low half, high half, and their difference. -/
module

public import Perennial.Proof.math.big.ProductFrame
public import Perennial.Proof.math.big.FixedSquare

@[expose] public section

noncomputable section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

namespace SquareFrame

variable {s z x : GoSlice} {F : IProp GF} {xs : List w64} {dx : DFrac}
variable (frame : SquareFrame s F z x xs dx)
include frame

/-- Keep the middle term on the stack while computing the low and high
squares, which both write into subranges of the original output. -/
theorem keep_middle (b t : GoSlice) (ts : List w64) :
    SquareFrame b (iprop(stackExtension s b t ∗ F ∗ t ↦* ts)) z x xs dx := by
  constructor
  · intro zs
    have h := covers_extension s b t _ ts (frame.borrow zs)
    unfold covers at *
    iintro ⟨⟨He, HF, Ht⟩, Hz, Hx⟩
    icases h $$ [$He $HF $Hz $Hx $Ht] with ⟨%ws, Hb, Hclose⟩
    iexists ws; iframe Hb
    iintro Hb
    icases Hclose $$ Hb with ⟨He, ⟨HF, Hz, Hx⟩, Ht⟩
    iframe
  intro r rs zs hr
  iintro ⟨Hr, ⟨-, HF, -⟩, Hz, Hx⟩
  iapply frame.fresh r rs zs hr $$ [$Hr $HF $Hz $Hx]

theorem suffix_output (k : w64) (lo : List w64)
    (hk : 0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z z.len) (ll : lo.length = sint.nat k) :
    SquareFrame s (iprop(F ∗ slice.slice z w64 (W64 0) k ↦* lo))
      (slice.slice z w64 k z.len) x xs dx := by
  constructor
  · intro zs
    have h := frame.borrow (lo ++ zs)
    unfold covers at *
    iintro ⟨⟨HF, Hlo⟩, Hz, Hx⟩
    have cut := ownSlice_split_all (GF := GF) k z (DFrac.own 1) (lo ++ zs) hk
    rw [List.take_left' ll, List.drop_left' ll] at cut
    ihave Hz := cut.2 $$ [$Hlo $Hz]
    icases h $$ [$HF $Hz $Hx] with ⟨%ws, Hs, Hclose⟩
    iexists ws; iframe Hs
    iintro Hs
    icases Hclose $$ Hs with ⟨HF, Hz, Hx⟩
    icases cut.1 $$ Hz with ⟨Hlo, Hz⟩
    iframe
  intro r rs zs hr
  iintro ⟨Hr, ⟨HF, Hlo⟩, Hz, Hx⟩
  ihave Hz := combine_words z k lo zs ll hk $$ [$Hlo $Hz]
  ihave %wf := ownSlice_wf $$ Hz
  ihave %h := frame.fresh r rs (lo ++ zs) hr $$ [$Hr $HF $Hz $Hx]
  ipureintro
  exact apart_slice r z _ _ (by omega) h

theorem slice_input (i j : w64)
    (hi : 0 ≤ sint.Z i ∧ sint.Z i ≤ sint.Z j ∧ sint.Z j ≤ sint.Z x.len) :
    SquareFrame s (iprop(F ∗ slice.slice x w64 (W64 0) i ↦*{dx} xs.take (sint.nat i) ∗
      slice.slice x w64 j x.len ↦*{dx} xs.drop (sint.nat j))) z
      (slice.slice x w64 i j) (subslice (sint.nat i) (sint.nat j) xs) dx := by
  have cut := ownSlice_slice (GF := GF) i j x dx xs hi
  constructor
  · intro zs
    have h := frame.borrow zs
    unfold covers at *
    iintro ⟨⟨HF, Hlo, Hhi⟩, Hz, Hmid⟩
    ihave Hx := cut.2 $$ [$Hlo $Hmid $Hhi]
    icases h $$ [$HF $Hz $Hx] with ⟨%ws, Hs, Hclose⟩
    iexists ws; iframe Hs
    iintro Hs
    icases Hclose $$ Hs with ⟨HF, Hz, Hx⟩
    icases cut.1 $$ Hx with ⟨Hlo, Hmid, Hhi⟩
    iframe
  intro t ts zs ht
  iintro ⟨Ht, ⟨HF, Hlo, Hhi⟩, Hz, Hmid⟩
  ihave Hx := cut.2 $$ [$Hlo $Hmid $Hhi]
  ihave %h := frame.fresh t ts zs ht $$ [$Ht $HF $Hz $Hx]
  ipureintro
  exact h

theorem prefix_output (k : w64) (tail : List w64)
    (hk : 0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z z.len) :
    SquareFrame s (iprop(F ∗ slice.slice z w64 k z.len ↦* tail))
      (slice.slice z w64 (W64 0) k) x xs dx := by
  constructor
  · intro zs
    have h := frame.borrow (zs ++ tail)
    unfold covers at *
    iintro ⟨⟨HF, Htail⟩, Hz, Hx⟩
    ihave %lz := ownSlice_len $$ Hz
    have l : zs.length = sint.nat k := by rw [lz.1, (slice_prefix_len _ _).1]
    have cut := ownSlice_split_all (GF := GF) k z (DFrac.own 1) (zs ++ tail) hk
    rw [List.take_left' l, List.drop_left' l] at cut
    ihave Hz := cut.2 $$ [$Hz $Htail]
    icases h $$ [$HF $Hz $Hx] with ⟨%ws, Hs, Hclose⟩
    iexists ws; iframe Hs
    iintro Hs
    icases Hclose $$ Hs with ⟨HF, Hz, Hx⟩
    icases cut.1 $$ Hz with ⟨Hz, Htail⟩
    iframe
  intro t ts zs ht
  iintro ⟨Ht, ⟨HF, Htail⟩, Hz, Hx⟩
  ihave %lz := ownSlice_len $$ Hz
  rw [(slice_prefix_len _ _).1] at lz
  ihave Hz := combine_words z k zs tail lz.1 hk $$ [$Hz $Htail]
  ihave %wf := ownSlice_wf $$ Hz
  ihave %h := frame.fresh t ts (zs ++ tail) ht $$ [$Ht $HF $Hz $Hx]
  ipureintro
  exact apart_slice t z _ _ (by word) h

theorem normalized (a : GoSlice)
    (ha : a = slice.slice x w64 (W64 0) a.len)
    (hb : 0 ≤ sint.Z a.len ∧ sint.Z a.len ≤ sint.Z x.len) :
    SquareFrame s (iprop(F ∗ slice.slice x w64 a.len x.len ↦*{dx} xs.drop (sint.nat a.len)))
      z a (xs.take (sint.nat a.len)) dx := by
  have cut := ownSlice_split_all (GF := GF) a.len x dx xs hb
  rw [← ha] at cut
  constructor
  · intro zs
    have h := frame.borrow zs
    unfold covers at *
    iintro ⟨⟨HF, Htail⟩, Hz, Ha⟩
    ihave Hx := cut.2 $$ [$Ha $Htail]
    icases h $$ [$HF $Hz $Hx] with ⟨%ws, Hs, Hclose⟩
    iexists ws; iframe Hs
    iintro Hs
    icases Hclose $$ Hs with ⟨HF, Hz, Hx⟩
    icases cut.1 $$ Hx with ⟨Ha, Htail⟩
    iframe
  intro r rs zs hr
  iintro ⟨Hr, ⟨HF, Htail⟩, Hz, Ha⟩
  ihave Hx := cut.2 $$ [$Ha $Htail]
  ihave %h := frame.fresh r rs zs hr $$ [$Hr $HF $Hz $Hx]
  ipureintro
  exact h

/-- The first recursive call writes into the newly allocated middle term
and reads the difference stored in the original output buffer. -/
theorem difference (b t : GoSlice) (zs : List w64) (ht : t.cap = t.len) :
    SquareFrame b (iprop(stackExtension s b t ∗ F ∗ x ↦*{dx} xs)) t z zs (DFrac.own 1) := by
  constructor
  · intro ts
    have h := covers_extension s b t _ ts (frame.borrow zs)
    unfold covers at *
    iintro ⟨⟨He, HF, Hx⟩, Ht, Hz⟩
    icases h $$ [$He $HF $Hz $Hx $Ht] with ⟨%ws, Hb, Hclose⟩
    iexists ws; iframe Hb
    iintro Hb
    icases Hclose $$ Hb with ⟨He, ⟨HF, Hz, Hx⟩, Ht⟩
    iframe
  intro r rs ts hr
  iintro ⟨Hr, -, Ht, -⟩
  ihave %ha := apart_prefix r t rs ts _ t.len hr ht $$ [$Hr $Ht]
  rw [← slice_slice_trivial (V := w64)] at ha
  ipureintro; exact ha

end SquareFrame


theorem wp_square_half {N : Nat} (square : fixedSquare (GF := GF) (hG := hG) N)
    (p : Loc) (b : GoSlice) (F : IProp GF) (z x a : GoSlice)
    (zs xs : List w64) (dx : DFrac)
    (hx : apart (GF := GF) (hG := hG) z x)
    (hl : 2 * xs.length ≤ zs.length) (hn : xs.length ≤ N)
    (ha : a = slice.slice x w64 (W64 0) a.len)
    (ba : 0 ≤ sint.Z a.len ∧ sint.Z a.len ≤ sint.Z x.len)
    (frame : SquareFrame b F z x xs dx) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ stackAfter p b ∗ F ∗ z ↦* zs ∗ x ↦*{dx} xs }}
      (App (App (Val (z @!! nat.ty @!! go!"sqr")) (Val #p)) (Val #a))
    {{ (r : GoSlice), RET #r; ∃ rs : List w64, stackAfter p b ∗ F ∗ z ↦* rs ∗ x ↦*{dx} xs ∗
        ⌜FixedResult (GF := GF) (hG := hG) z r zs rs
          (natValue (xs.take (sint.nat a.len)) * natValue (xs.take (sint.nat a.len)))⌝ }} := by
  iintro %Φ ⟨#Hpkg, Hp, HF, Hz, Hx⟩ HΦ
  ihave %wx := ownSlice_wf $$ Hx
  ihave %lx := ownSlice_len $$ Hx
  ihave %lz := ownSlice_len $$ Hz
  have ax : apart (GF := GF) (hG := hG) z a := by
    rw [ha]; exact apart_slice z x _ _ (by word) hx
  let k := a.len + a.len
  have hk : 0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z z.len := by unfold k; word
  have lk : sint.nat k = 2 * (xs.take (sint.nat a.len)).length := by
    rw [List.length_take]; unfold k; word
  have l : (zs.take (sint.nat k)).length = sint.nat k := by
    rw [List.length_take, Nat.min_eq_left (by word)]
  have cut := ownSlice_split_all (GF := GF) a.len x dx xs ba
  rw [← ha] at cut
  icases cut.1 $$ Hx with ⟨Ha, Htail⟩
  icases (ownSlice_split_all k z _ zs hk).1 $$ Hz with ⟨Hout, Hrest⟩
  wp_apply square p b _ z (slice.slice z w64 (W64 0) k) a (zs.take (sint.nat k))
    (xs.take (sint.nat a.len)) dx (by rw [(slice_prefix_len _ _).1]) ax (l.trans lk)
    (by rw [List.length_take]; omega) ((frame.normalized a ha ba).prefix_output k _ hk)
    $$ [$Hp $HF $Htail $Hrest $Hout $Ha] as %r ⟨%rs, Hp, ⟨⟨HF,Htail⟩,Hrest⟩, Hout, Ha, %hr⟩
  ihave %lr := ownSlice_len $$ Hout
  rw [(slice_prefix_len _ _).1] at lr
  ihave Hz := combine_words z k rs _ lr.1 hk $$ [$Hout $Hrest]
  ihave Hx := cut.2 $$ [$Ha $Htail]
  iapply HΦ; iexists _; iframe; ipureintro; exact hr.extend hk l lr.1

end Perennial.math.big
