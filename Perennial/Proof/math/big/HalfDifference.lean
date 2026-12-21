/- Subtraction of normalized halves with ownership of the entire input buffers. -/
module

public import Perennial.Proof.math.big.SignedDifference

@[expose] public section

noncomputable section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : math.big.Assumptions]

structure HalfPrefix (x a : GoSlice) (xs : List w64) : Prop where
  eq : a = slice.slice x w64 (W64 0) a.len
  bounds : 0 ≤ sint.Z a.len ∧ sint.Z a.len ≤ sint.Z x.len
  normal : natNormalized (xs.take (sint.nat a.len))
  value : natValue (xs.take (sint.nat a.len)) = natValue xs

theorem wp_sub_halves
    (cmp : nat.cmp.spec (GF := GF) (hG := hG))
    (make : nat.make.spec (GF := GF) (hG := hG))
    (vec : subVV.spec (GF := GF) (hG := hG))
    (wordSub : subVW.spec (GF := GF) (hG := hG))
    (norm : nat.norm.spec (GF := GF) (hG := hG))
    (u v w : Loc) (z x y a c : GoSlice) (zs xs ys : List w64) (dx dy : DFrac)
    (lx : xs.length ≤ zs.length) (ly : ys.length ≤ zs.length)
    (ha : HalfPrefix (GF := GF) (hG := hG) x a xs)
    (hc : HalfPrefix (GF := GF) (hG := hG) y c ys) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗
       u ↦ Int'.mk false z ∗ v ↦ Int'.mk false a ∗ w ↦ Int'.mk false c ∗
       z ↦* zs ∗ x ↦*{dx} xs ∗ y ↦*{dy} ys }}
      (App (App (Val (u @!! go.GoType.PointerType Int'.ty @!! go!"Sub")) (Val #v)) (Val #w))
    {{ RET #u; ∃ (r : GoSlice) (rs : List w64) (sr : Bool),
       u ↦ Int'.mk sr r ∗ v ↦ Int'.mk false a ∗ w ↦ Int'.mk false c ∗
       z ↦* rs ∗ x ↦*{dx} xs ∗ y ↦*{dy} ys ∗
       ⌜r = slice.slice z w64 (W64 0) r.len ∧ (0 ≤ sint.Z r.len ∧ sint.Z r.len ≤ sint.Z z.len) ∧
         (if sr then -natValue (rs.take (sint.nat r.len)) else natValue (rs.take (sint.nat r.len))) =
           natValue xs - natValue ys⌝ }} := by
  iintro %Φ ⟨#Hpkg, Hu, Hv, Hw, Hz, Hx, Hy⟩ HΦ
  have cx := ownSlice_split_all (GF := GF) a.len x dx xs ha.bounds
  have cy := ownSlice_split_all (GF := GF) c.len y dy ys hc.bounds
  rw [← ha.eq] at cx
  rw [← hc.eq] at cy
  icases cx.1 $$ Hx with ⟨Ha, Htx⟩
  icases cy.1 $$ Hy with ⟨Hc, Hty⟩
  wp_apply wp_sub_headers cmp make vec wordSub norm u v w z a c zs _ _ dx dy
    (by rw [List.length_take]; omega) (by rw [List.length_take]; omega) ha.normal hc.normal
    $$ [$Hu $Hv $Hw $Hz $Ha $Hc] as ⟨%r, %rs, %sr, Hu, Hv, Hw, Hz, Ha, Hc, %hr⟩
  ihave Hx := cx.2 $$ [$Ha $Htx]
  ihave Hy := cy.2 $$ [$Hc $Hty]
  iapply HΦ
  iexists r, rs, sr
  iframe
  ipureintro
  rw [← ha.value, ← hc.value]
  exact ⟨hr.1, ⟨hr.2.1,hr.2.2.1⟩,hr.2.2.2.2.2⟩

end Perennial.math.big
