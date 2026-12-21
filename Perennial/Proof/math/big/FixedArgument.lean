/- A caller using the nat wrapper of ModInverse keeps the original first slice. -/
module

public import Perennial.Proof.math.big.Euclidean
public import Perennial.Spec.math.big.nat__set
public import Perennial.Spec.math.big.Int__Abs

@[expose] public section

noncomputable section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

abbrev SliceArg := Option (GoSlice × List w64)

def argument (f : SliceArg) (p : Loc) (x : Int) (dq : DFrac := .own 1) : IProp GF :=
  match f with
  | none => ownInt p x dq
  | some (s, ws) => iprop(p ↦{dq} Int'.mk false s ∗ s ↦*{dq} ws ∗ ownSliceCap w64 s dq ∗
      ⌜0 < x ∧ natValue ws = x ∧ natNormalized ws⌝)

theorem argument.own (f : SliceArg) (p : Loc) (x : Int) (dq : DFrac := .own 1) :
    argument (GF := GF) f p x dq ⊢ ownInt p x dq := by
  rcases f with _ | ⟨s, ws⟩
  · unfold argument; iintro H; iframe
  simp only [argument]
  iintro ⟨Hp, Hs, Hc, %h⟩
  unfold ownInt
  iexists Int'.mk false s, ws; iframe
  ipureintro; exact ⟨h.2.1.symm, h.2.2, fun _ => rfl⟩

theorem argument.ne (f : SliceArg) (p q : Loc) (z x : Int) (dq : DFrac := .own 1) :
    (ownInt p z ∗ argument f q x dq : IProp GF) ⊢ ⌜p ≠ q⌝ := by
  iintro ⟨Hp, Hq⟩
  ihave Hq := argument.own f q x dq $$ Hq
  iapply ownInt_ne_frac p q z x dq $$ [$Hp $Hq]

theorem argument.read (f : SliceArg) (p : Loc) (x : Int) (dq : DFrac := .own 1) :
    argument (GF := GF) f p x dq ⊢ ∃ a : Int', p ↦{dq} a ∗ (p ↦{dq} a -∗ argument f p x dq) ∗
      ⌜a.neg' = decide (x < 0)⌝ := by
  rcases f with _ | ⟨s, ws⟩
  · simp only [argument]; exact read_int p x dq
  simp only [argument]
  iintro ⟨Hp, Hs, Hc, %h⟩
  iexists Int'.mk false s; iframe Hp
  isplitl
  · iintro Hp; iframe; ipureintro; exact h
  ipureintro; rw [decide_eq_false (by omega)]

variable [package_sem : math.big.Assumptions]

theorem wp_set_argument (set : nat.set.spec (GF := GF) (hG := hG))
    (s : GoSlice) (ws : List w64) (p q : Loc) (z x : Int) (hne : p ≠ q) (dq : DFrac := .own 1) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ ownInt p z ∗ argument (some (s, ws)) q x dq }}
      (App (Val (p @!! go.GoType.PointerType Int'.ty @!! go!"Set")) (Val #q))
    {{ RET #p; ownInt p x ∗ argument (some (s, ws)) q x dq }} := by
  wp_start as ⟨Hp, Hq⟩
  simp only [argument]
  iunfold ownInt at Hp
  icases Hp with ⟨%a, %vs, Hp, Hv, Hvc, -⟩
  icases Hq with ⟨Hq, Hs, Hc, %h⟩
  icases readIntHeader _ _ _ $$ Hq with ⟨Hqn, Hqa, Hqc⟩
  wp_auto
  rw [decide_eq_false hne]
  wp_auto
  wp_method_call
  wp_auto
  have call := set a.abs' vs s ws (some dq) (by simp [sameInput]) a.abs' rfl rfl
  simp only [operand] at call
  wp_apply call $$ [$Hv $Hvc $Hs] as %r ⟨Hr, Hrc, -, Hs⟩
  ihave Hq := Hqc $$ Hqn Hqa
  iapply HΦ
  isplitl [Hp Hr Hrc]
  · unfold ownInt; iexists _, ws; iframe
    ipureintro; exact ⟨h.2.1.symm, h.2.2, fun _ => rfl⟩
  iframe; ipureintro; exact h

theorem wp_abs_argument (dq : DFrac) (abs : math.big.Int.Abs.fracSpec (GF := GF) (hG := hG) dq)
    (set : nat.set.spec (GF := GF) (hG := hG)) (f : SliceArg) (p q : Loc) (z x : Int) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ ownInt p z ∗ argument f q x dq }}
      (App (Val (p @!! go.GoType.PointerType Int'.ty @!! go!"Abs")) (Val #q))
    {{ RET #p; ownInt p (x.natAbs : Int) ∗ argument f q x dq }} := by
  iintro %Φ ⟨#Hpkg, Hp, Hq⟩ HΦ
  ihave %hne := argument.ne f p q z x dq $$ [$Hp $Hq]
  rcases f with _ | ⟨s,ws⟩
  · have call := abs p q z x
    simp only [hne, ↓reduceIte] at call
    simp only [argument]
    wp_apply call $$ [$Hq $Hp] as ⟨Hp,Hq⟩
    iapply HΦ; iframe
  rw [method_unfold]
  wp_call
  wp_auto
  wp_apply wp_set_argument set s ws p q z x hne dq $$ [$Hp $Hq] as ⟨Hp, Hq⟩
  iunfold ownInt at Hp
  icases Hp with ⟨%a, %vs, Hp, Hv, Hc, %hx, %hn, -⟩
  wp_auto
  iapply HΦ; iframe Hq
  unfold ownInt; iexists _, vs; iframe
  ipureintro
  refine ⟨?_, hn, fun _ => rfl⟩
  have := natValue_nonneg vs
  simp only [Bool.false_eq_true, ↓reduceIte]
  split at hx <;> omega

end Perennial.math.big
