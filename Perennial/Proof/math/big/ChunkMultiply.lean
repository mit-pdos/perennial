/-
Multiply a chunk into the scratch buffer used by nat.mul. Its previous
result can be shorter than the space needed for the next iteration.
-/
module

public import Perennial.Proof.math.big.ProductFrame

@[expose] public section

noncomputable section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- Index the recursive call by the sum of the operand lengths. A full
chunk need not reduce the shorter operand, but always reduces this sum. -/
abbrev fixedMul (N : Nat) : Prop :=
  ∀ (p : Loc) (b : GoSlice) (F : IProp GF) (s z x y : GoSlice)
    (zs xs ys : List w64) (dx dy : DFrac),
    z = slice.slice s w64 (W64 0) z.len →
    apart (GF := GF) (hG := hG) s x → apart (GF := GF) (hG := hG) s y →
    zs.length = xs.length + ys.length → zs.length ≤ N →
    ProductFrame b F z x y xs ys dx dy →
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ stackAfter p b ∗
       F ∗ z ↦* zs ∗ x ↦*{dx} xs ∗ y ↦*{dy} ys }}
      (App (App (App (Val (s @!! nat.ty @!! go!"mul")) (Val #p)) (Val #x)) (Val #y))
    {{ (r : GoSlice), RET #r; ∃ rs : List w64, stackAfter p b ∗ F ∗ z ↦* rs ∗
        x ↦*{dx} xs ∗ y ↦*{dy} ys ∗
        ⌜FixedResult (GF := GF) (hG := hG) z r zs rs (natValue xs * natValue ys)⌝ }}

theorem wp_mul_scratch {N : Nat} (mul : fixedMul (GF := GF) (hG := hG) N)
    (p : Loc) (b : GoSlice) (F : IProp GF) (s t x y : GoSlice)
    (ts xs ys : List w64) (dx dy : DFrac)
    (hs : s = slice.slice t w64 (W64 0) s.len)
    (hx : apart (GF := GF) (hG := hG) t x) (hy : apart (GF := GF) (hG := hG) t y)
    (hl : xs.length + ys.length ≤ ts.length) (hn : xs.length + ys.length ≤ N)
    (frame : ProductFrame b F t x y xs ys dx dy) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ stackAfter p b ∗
       F ∗ t ↦* ts ∗ x ↦*{dx} xs ∗ y ↦*{dy} ys }}
      (App (App (App (Val (s @!! nat.ty @!! go!"mul")) (Val #p)) (Val #x)) (Val #y))
    {{ (r : GoSlice), RET #r; ∃ rs : List w64, stackAfter p b ∗ F ∗ t ↦* rs ∗
        x ↦*{dx} xs ∗ y ↦*{dy} ys ∗
        ⌜FixedResult (GF := GF) (hG := hG) t r ts rs (natValue xs * natValue ys)⌝ }} := by
  iintro %Φ ⟨#Hpkg, Hp, HF, Ht, Hx, Hy⟩ HΦ
  ihave %lt := ownSlice_len $$ Ht
  ihave %lx := ownSlice_len $$ Hx
  ihave %ly := ownSlice_len $$ Hy
  let k := x.len + y.len
  have hk : 0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z t.len := by unfold k; word
  have lk : sint.nat k = xs.length + ys.length := by unfold k; word
  have l : (ts.take (sint.nat k)).length = sint.nat k := by
    rw [List.length_take, Nat.min_eq_left (by omega)]
  have sep (v : GoSlice) (h : apart (GF := GF) (hG := hG) t v) :
      apart (GF := GF) (hG := hG) s v := by
    rw [hs]
    simpa only [apart, sliceIndexRef, slice.slice, show sint.Z (W64 0) = 0 from rfl,
      go.arrayIndexRef_0, show t.cap - W64 0 = t.cap by word] using h
  have he : slice.slice t w64 (W64 0) k = slice.slice s w64 (W64 0) k := by
    rw [hs, slice_slice_zero _ _ _ _ (by decide)]
  icases (ownSlice_split_all k t _ ts hk).1 $$ Ht with ⟨Hz, Htail⟩
  wp_apply mul p b _ s (slice.slice t w64 (W64 0) k) x y (ts.take (sint.nat k)) xs ys dx dy
    (by rw [(slice_prefix_len _ _).1]; exact he) (sep x hx) (sep y hy) (l.trans lk) (by omega)
    (frame.prefix_output k _ hk) $$ [$Hp $HF $Htail $Hz $Hx $Hy]
    as %r ⟨%rs, Hp, ⟨HF,Htail⟩, Hz, Hx, Hy, %hr⟩
  ihave %lr := ownSlice_len $$ Hz
  rw [(slice_prefix_len _ _).1] at lr
  ihave Ht := combine_words t k rs _ lr.1 hk $$ [$Hz $Htail]
  iapply HΦ
  iexists _
  iframe
  ipureintro
  exact hr.extend hk l lr.1

end Perennial.math.big
