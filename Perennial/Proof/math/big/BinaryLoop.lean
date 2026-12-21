/- The high word has a variable bit count. Every later word has 64 bits. -/
module

public import Perennial.Proof.math.big.BinaryStep

@[expose] public section

noncomputable section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

def binaryCond [GooseExts] [GoGlobalContext] (first : Bool) (j w : Loc) : val :=
  let bound : Expr := if first then gl(![go.int] #w) else gl((Convert go.untypedInt go.int) _W)
  glv(λ: <>, ![go.int] #j <⟨go.int⟩ bound)

def binaryLoop [GooseExts] [GoGlobalContext] (first : Bool)
    (j w stk x m z zz q r v : Loc) : Expr :=
  App (App (App (Val doFor) (Val (binaryCond first j w)))
    (Val (binaryBody stk x m z zz q r v)))
    (Val glv(λ: <>, do: #j <-[go.int] ![go.int] #j +⟨go.int⟩ #(W64 1)))

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

def binaryWidth (first : Bool) (w : Loc) (width : w64) : IProp GF :=
  if first then iprop(w ↦ width) else iprop(⌜width = W64 64⌝)

theorem wp_binaryCond (first : Bool) (j w : Loc) (k width : w64) :
    {{ (j ↦ k ∗ binaryWidth first w width : IProp GF) }}
      (App (Val (binaryCond first j w)) (Val #()))
    {{ RET #(decide (sint.Z k < sint.Z width)); j ↦ k ∗ binaryWidth first w width }} := by
  unfold binaryWidth binaryCond
  cases first <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · iintro %Φ ⟨Hj, %hw⟩ HΦ; subst width
    wp_auto; iapply HΦ; iframe; ipureintro; rfl
  iintro %Φ ⟨Hj, Hw⟩ HΦ
  wp_auto; iapply HΦ; iframe

variable [package_sem : math.big.Assumptions]

theorem wp_binaryLoopFor {P : Int → Prop}
    (down : ∀ x y, x ≤ y → P y → P x)
    (mul : binaryMul (GF := GF) (hG := hG) P)
    (sqr : binarySqr (GF := GF) (hG := hG) P)
    (div : magnitudeDivFor (GF := GF) (hG := hG) P)
    (first : Bool) (j_ptr w_ptr stk_ptr x_ptr m_ptr z_ptr zz_ptr q_ptr r_ptr v_ptr p : Loc)
    (sn : w64) (x m : GoSlice) (xs ms : List w64) (dx dm : DFrac) (v width : w64)
    (e target : Nat) (nx : natNormalized xs) (nm : natNormalized ms) (hw : width.toNat ≤ 64)
    (start : BinaryScan target width.toNat v e)
    (bound : BinaryBound P (natValue xs) (natValue ms) target) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ optionalStack p sn ∗ stk_ptr ↦ p ∗
       x_ptr ↦ x ∗ m_ptr ↦ m ∗ v_ptr ↦ v ∗ x ↦*{dx} xs ∗ ownSliceCap w64 x dx ∗ m ↦*{dm} ms ∗
       j_ptr ↦ W64 0 ∗ binaryWidth first w_ptr width ∗
       binaryState z_ptr zz_ptr q_ptr r_ptr (natValue xs) (natValue ms) e }}
      (binaryLoop first j_ptr w_ptr stk_ptr x_ptr m_ptr z_ptr zz_ptr q_ptr r_ptr v_ptr)
    {{ RET executeVal; ∃ u : w64, optionalStack p sn ∗ stk_ptr ↦ p ∗ x_ptr ↦ x ∗ m_ptr ↦ m ∗
       v_ptr ↦ u ∗ x ↦*{dx} xs ∗ ownSliceCap w64 x dx ∗ m ↦*{dm} ms ∗
       binaryState z_ptr zz_ptr q_ptr r_ptr (natValue xs) (natValue ms) target }} := by
  iintro %Φ ⟨#Hpkg, Hp, stk, x, m, v, Hx, Hxc, Hm, j, Hw, H⟩ HΦ
  unfold binaryLoop
  ihave HI : (∃ (i u : w64) (a : Nat), "j" ∷ j_ptr ↦ i ∗ "v" ∷ v_ptr ↦ u ∗
      "H" ∷ binaryState z_ptr zz_ptr q_ptr r_ptr (natValue xs) (natValue ms) a ∗
      "%hi" ∷ ⌜i.toNat ≤ width.toNat ∧ BinaryScan target (width.toNat-i.toNat) u a⌝ :
      IProp GF) $$ [j v H]
  · iexists (W64 0), v, e; iframe
    ipureintro; exact ⟨Nat.zero_le _, start⟩
  wp_for_core
  iNamed HI
  wp_apply wp_binaryCond first j_ptr w_ptr i width $$ [$j $Hw] as ⟨j, Hw⟩
  cleanup_bool_decide
  by_cases more : sint.Z i < sint.Z width
  · rw [decide_eq_true more, ite_eq_left rfl]
    have le : a ≤ target := by
      have hv := hi.2.value
      have hp : 2^(64-(width.toNat-i.toNat)) ≤ (2:Nat)^64 :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have := Nat.mul_le_mul_left target hp
      omega
    wp_apply wp_binaryBody down mul sqr div stk_ptr x_ptr m_ptr z_ptr zz_ptr q_ptr r_ptr v_ptr
      p sn x m xs ms dx dm u a nx nm (bound.prefix le) $$ [$Hp $stk $x $m $v $Hx $Hxc $Hm $H]
      as ⟨Hp, stk, x, m, v, Hx, Hxc, Hm, H⟩
    wp_for_post
    iframe
    iexists (i+W64 1), (u <<< W64 1), (a*2+highBit u)
    iframe
    ipureintro
    have h : i.toNat < width.toNat := by word
    rw [show (i+W64 1).toNat = i.toNat+1 by word, ← Nat.sub_sub]
    exact ⟨h, hi.2.step (by omega)⟩
  rw [decide_eq_false more, ite_eq_right (by decide), ite_eq_right (by decide)]
  have hh := hi.2
  rw [show width.toNat-i.toNat = 0 by word] at hh
  rw [hh.finish]
  iapply HΦ; iexists u; iframe

end Perennial.math.big
