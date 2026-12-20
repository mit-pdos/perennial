/- Powers used to construct the divisor table. -/
module

public import Perennial.Proof.math.big.EvenPower
public import Perennial.Proof.math.big.Karatsuba
public import Perennial.Spec.math.big.nat__setWord
@[expose] public section

noncomputable section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : math.big.Assumptions]

theorem wp_expWW (power : magnitudePower (GF := GF) (hG := hG) 1)
    (set : nat.setWord.spec (GF := GF) (hG := hG))
    (p : Loc) (sn : w64) (s : GoSlice) (ws : List w64) (x y : w64) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ optionalStack p sn ∗
       s ↦* ws ∗ ownSliceCap w64 s (DFrac.own 1) }}
      (App (App (App (Val (s @!! nat.ty @!! go!"expWW")) (Val #p)) (Val #x)) (Val #y))
    {{ (r : GoSlice), RET #r; ∃ rs : List w64, optionalStack p sn ∗
       r ↦* rs ∗ ownSliceCap w64 r (DFrac.own 1) ∗
       ⌜natNormalized rs ∧ (natValue rs).toNat = x.toNat^y.toNat⌝ }} := by
  wp_start as ⟨Hp,Hs,Hsc⟩
  wp_auto
  wp_apply set slice.nil [] x $$ [] as %a ⟨Ha,Hac,-⟩
  · isplitr
    · iapply ownSlice_nil
    iapply ownSliceCap_nil
  wp_apply set slice.nil [] y $$ [] as %c ⟨Hc,Hcc,-⟩
  · isplitr
    · iapply ownSlice_nil
    iapply ownSliceCap_nil
  have single (z : w64) :
      natNormalized (if z = W64 0 then [] else [z]) ∧
      natValue (if z = W64 0 then [] else [z]) = uint.Z z := by
    split
    · subst z; exact ⟨by simp [natNormalized],rfl⟩
    rename_i nz
    simp only [natNormalized,natValue,List.getLast?_singleton,Option.some.injEq,ne_eq,Int.mul_zero,Int.add_zero]
    exact ⟨nz,trivial⟩
  wp_method_call; wp_auto
  wp_apply power p sn s a c slice.nil ws _ _ [] _ _ (DFrac.own 1) false
    (single x).1 (single y).1 (by simp [natNormalized]) (by decide)
    $$ [$Hp $Ha $Hac $Hc $Hcc Hs Hsc] as %r ⟨%rs,Hp,Hr,Hrc,-,-,-,-,-,%hr⟩
  · isplitl [Hs Hsc]
    · unfold powerBuffer; ileft; iframe
    iapply ownSlice_nil
  iapply HΦ; iexists rs; iframe; ipureintro
  rw [hr.2,(single x).2,(single y).2,show natValue [] = 0 by rfl,Int.emod_zero]
  exact ⟨hr.1,by simp [uint.Z,Int.toNat_pow_of_nonneg]⟩

end Perennial.math.big
