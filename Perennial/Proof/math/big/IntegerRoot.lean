/- The nonnegative domain of Int.Sqrt. -/
module

public import Perennial.Proof.math.big.MagnitudeRoot

@[expose] public section

noncomputable section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : math.big.Assumptions]

theorem wp_integerRootFor {Q : Int → Prop} (root : magnitudeRootFor (GF := GF) (hG := hG) Q)
    (p q : Loc) (z x : Int) (hx : 0 ≤ x) (size : Q x) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ ownInt q x ∗
        (if p = q then iprop(True) else ownInt p z) }}
      (App (Val (p @!! go.GoType.PointerType Int'.ty @!! go!"Sqrt")) (Val #q))
    {{ RET #p; ownInt p (floorRoot x) ∗ (if p = q then iprop(True) else ownInt q x) }} := by
  wp_start as ⟨Hq, Hp⟩
  unfold ownInt
  icases Hq with ⟨%b, %xs, Hq, Hxs, Hxc, %h, %nx, %zx⟩
  have nn : b.neg' = false := by
    split at h
    · rename_i neg
      have hpos := natValue_pos xs (fun e => by simp [zx e] at neg) nx
      omega
    simp_all only [Bool.not_eq_true]
  have val : x = natValue xs := by simpa [nn] using h
  wp_auto
  rw [nn]
  by_cases he : p = q
  · subst q
    simp only [↓reduceIte]
    wp_auto
    wp_method_call
    wp_auto
    have call := root null (W64 0) b.abs' b.abs' xs xs none (by simp [sameInput]) nx (val ▸ size)
    simp only [optionalStack, ↓reduceIte, productOperand] at call
    wp_apply call $$ [$Hxs $Hxc] as %r ⟨%rs, -, Hr, Hrc, -, %hr⟩
    iapply HΦ
    iframe Hp
    iexists _, rs
    iframe
    ipureintro
    exact ⟨by simp [hr.2, val], hr.1, fun _ => rfl⟩
  simp only [ite_eq_right he]
  icases Hp with ⟨%a, %ws, Hp, Hws, Hwc, -⟩
  wp_auto
  wp_method_call
  wp_auto
  have call := root null (W64 0) a.abs' b.abs' ws xs (some (DFrac.own 1)) (by simp [sameInput]) nx (val ▸ size)
  simp only [optionalStack, ↓reduceIte, productOperand] at call
  wp_apply call $$ [$Hws $Hwc $Hxs $Hxc] as %r ⟨%rs, -, Hr, Hrc, ⟨Hxs, Hxc⟩, %hr⟩
  iapply HΦ
  isplitl [Hp Hr Hrc]
  · iexists _, rs
    iframe
    ipureintro
    exact ⟨by simp [hr.2, val], hr.1, fun _ => rfl⟩
  iexists b, xs
  iframe
  ipureintro; exact ⟨h, nx, zx⟩

theorem wp_integerRoot (root : magnitudeRoot (GF := GF) (hG := hG))
    (p q : Loc) (z x : Int) (hx : 0 ≤ x) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ ownInt q x ∗
        (if p = q then iprop(True) else ownInt p z) }}
      (App (Val (p @!! go.GoType.PointerType Int'.ty @!! go!"Sqrt")) (Val #q))
    {{ RET #p; ownInt p (floorRoot x) ∗ (if p = q then iprop(True) else ownInt q x) }} :=
  wp_integerRootFor (Q := fun _ => True)
    (fun p n z x zs xs dx ax nx _ => root p n z x zs xs dx ax nx) p q z x hx trivial

end Perennial.math.big
