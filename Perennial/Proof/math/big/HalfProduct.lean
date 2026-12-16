/- Multiplying the normalized prefixes of two Karatsuba halves. -/
module

public import Perennial.Proof.math.big.SignedProduct
public import Perennial.Proof.math.big.KaratsubaFrame

@[expose] public section

noncomputable section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

variable [package_sem : math.big.Assumptions]

theorem wp_mul_halves {N : Nat} (mul : fixedMul (GF := GF) (hG := hG) N)
    (p : Loc) (b : GoSlice) (F : IProp GF) (u v w : Loc) (z x y a c : GoSlice)
    (sx sy : Bool) (zs xs ys : List w64) (dx dy : DFrac)
    (hx : apart (GF := GF) (hG := hG) z x) (hy : apart (GF := GF) (hG := hG) z y)
    (hl : xs.length + ys.length ≤ zs.length) (hn : xs.length + ys.length ≤ N)
    (ha : a = slice.slice x w64 (W64 0) a.len) (ba : 0 ≤ sint.Z a.len ∧ sint.Z a.len ≤ sint.Z x.len)
    (hc : c = slice.slice y w64 (W64 0) c.len) (bc : 0 ≤ sint.Z c.len ∧ sint.Z c.len ≤ sint.Z y.len)
    (frame : ProductFrame b F z x y xs ys dx dy) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ stackAfter p b ∗
       u ↦ Int'.mk false z ∗ v ↦ Int'.mk sx a ∗ w ↦ Int'.mk sy c ∗
       F ∗ z ↦* zs ∗ x ↦*{dx} xs ∗ y ↦*{dy} ys }}
      (App (App (App (Val (u @!! go.GoType.PointerType Int'.ty @!! go!"mul"))
        (Val #p)) (Val #v)) (Val #w))
    {{ RET #(); ∃ (r : GoSlice) (rs : List w64) (sr : Bool), stackAfter p b ∗
        u ↦ Int'.mk sr r ∗ F ∗ z ↦* rs ∗ x ↦*{dx} xs ∗ y ↦*{dy} ys ∗
        ⌜FixedResult (GF := GF) (hG := hG) z r zs rs
          (natValue (xs.take (sint.nat a.len)) * natValue (ys.take (sint.nat c.len))) ∧
          (sx = false → sy = false → sr = false) ∧
          (if sr then -natValue (rs.take (sint.nat r.len)) else natValue (rs.take (sint.nat r.len))) =
            (if sx then -natValue (xs.take (sint.nat a.len)) else natValue (xs.take (sint.nat a.len))) *
            (if sy then -natValue (ys.take (sint.nat c.len)) else natValue (ys.take (sint.nat c.len)))⌝ }} := by
  iintro %Φ ⟨#Hpkg, Hp, Hu, Hv, Hw, HF, Hz, Hx, Hy⟩ HΦ
  have fr := ((frame.normalized_left a ha ba).swap.normalized_left c hc bc).swap
  by_cases heq : v = w
  · subst w
    ihave Hv := typedPointsto_split _ _ _ $$ Hv
    ihave Hw := typedPointsto_split _ _ _ $$ Hw
    simp only [TypedPointsto.typedPointstoDef]
    icases Hv with ⟨Hn, -⟩
    icases Hw with ⟨Hm, -⟩
    ihave Hn := typedPointsto_split _ _ _ $$ Hn
    ihave Hm := typedPointsto_split _ _ _ $$ Hm
    simp only [typedPointstoDef_heap]
    icombine Hn Hm gives % ⟨hv, _⟩
    exact absurd (DFrac.valid_own_op hv) (by simp)
  ihave %wx := ownSlice_wf $$ Hx
  ihave %wy := ownSlice_wf $$ Hy
  have ax : apart (GF := GF) (hG := hG) z a := by
    rw [ha]; exact apart_slice z x _ _ (by word) hx
  have ay : apart (GF := GF) (hG := hG) z c := by
    rw [hc]; exact apart_slice z y _ _ (by word) hy
  have cutx := ownSlice_split_all (GF := GF) a.len x dx xs ba
  have cuty := ownSlice_split_all (GF := GF) c.len y dy ys bc
  rw [← ha] at cutx
  rw [← hc] at cuty
  icases cutx.1 $$ Hx with ⟨Ha, Hxt⟩
  icases cuty.1 $$ Hy with ⟨Hc, Hyt⟩
  wp_apply wp_mul_headers mul p b _ u v w z a c false sx sy zs (xs.take (sint.nat a.len))
    (ys.take (sint.nat c.len)) dx dy heq ax ay
    (by rw [List.length_take, List.length_take]; omega)
    (by rw [List.length_take, List.length_take]; omega) fr
    $$ [$Hp $Hu $Hv $Hw $HF $Hxt $Hyt $Hz $Ha $Hc]
    as ⟨%r, %rs, %sr, Hp, Hu, -, -, ⟨⟨HF, Hxt⟩, Hyt⟩, Hz, Ha, Hc, %hr⟩
  ihave Hx := cutx.2 $$ [$Ha $Hxt]
  ihave Hy := cuty.2 $$ [$Hc $Hyt]
  ihave %lr := ownSlice_len $$ Hz
  iapply HΦ
  iexists r, rs, sr
  iframe
  ipureintro
  refine ⟨hr.1, ?_, by rw [hr.1.result]; exact hr.2.2⟩
  intro hsx hsy
  by_cases hz : sint.nat r.len = 0
  · exact hr.2.1 hz
  have hbound := hr.1.bounds
  have hpos := natValue_pos _ (by
    intro he
    have l := congrArg List.length he
    rw [List.length_take, List.length_nil] at l
    word) hr.1.normal
  rw [hr.1.result] at hpos
  have hval := hr.2.2
  cases sr <;> simp [hsx, hsy] at hval ⊢
  omega




end Perennial.math.big
