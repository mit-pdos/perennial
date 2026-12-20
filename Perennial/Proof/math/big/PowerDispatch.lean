/- Short-circuiting tests and deferred stack cleanup in nat.expNN. -/
module

public import Perennial.Proof.math.big.EvenPower
public import Perennial.Proof.math.big.WindowedPower
public import Perennial.Proof.math.big.ScratchDivision
public import Perennial.Proof.math.big.BinaryLoop
public import Perennial.Spec.math.big.nat__isPow2
public import Perennial.Spec.math.big.nlz

@[expose] public section

noncomputable section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

theorem is_one_word (ws : List w64) (hn : natNormalized ws) :
    natValue ws = 1 ↔ ws = [W64 1] := by
  constructor
  · intro h
    have he : ws ≠ [] := by intro he; rw [he, natValue] at h; omega
    obtain ⟨w, rfl⟩ := natValue_one_word ws he hn (by omega)
    simp only [natValue, Int.mul_zero, Int.add_zero] at h
    rw [show w = W64 1 by word]
  intro h; rw [h]; rfl

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

theorem stack_present (p : Loc) (sn : w64) :
    ownStack (GF := GF) p sn ⊢ ⌜p ≠ null⌝ := by
  unfold ownStack; iintro ⟨%s, %ws, Hp, -⟩
  iapply typedPointsto_not_null $$ Hp

def freeLater (p : Loc) : GoFunc :=
  func.mk BAnon BAnon (Seq (App (Val (p @!! go.GoType.PointerType stack.ty @!! go!"free")) (Val #()))
    (App (Val #(func.mk BAnon BAnon #())) (Val #())))

def powerCleanup (p ptr : Loc) (sn len : w64) (f : GoFunc) : Prop :=
  (p = null ∧ f = freeLater (GF := GF) ptr) ∨
    (p = ptr ∧ sn = len ∧ f = func.mk BAnon BAnon #())

theorem wp_powerCleanup (free : stack.free.spec (GF := GF) (hG := hG))
    (p ptr : Loc) (sn len : w64) (f : GoFunc) (h : powerCleanup (GF := GF) p ptr sn len f) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ ownStack ptr len }}
      (App (Val #f) (Val #()))
    {{ RET #(); optionalStack p sn }} := by
  iintro %Φ ⟨#Hpkg, Hp⟩ HΦ
  ihave %hn := stack_present ptr len $$ Hp
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · unfold freeLater
    wp_auto
    wp_apply free ptr len $$ [$Hp]
    iapply HΦ
    simp only [optionalStack, ↓reduceIte]
    ipureintro; trivial
  wp_auto
  iapply HΦ
  simp only [optionalStack, hn, ↓reduceIte]
  iframe


def testOne (p : Loc) (len : w64) : Expr :=
  If (Val #(decide (len = W64 1)))
    gl((![Word.ty] ((IndexRef nat.ty) (![nat.ty] #p, #(W64 0)))) =⟨Word.ty⟩ #(W64 1))
    (Val #false)

variable [package_sem : math.big.Assumptions]

theorem wp_testOne (p : Loc) (x : GoSlice) (xs : List w64) (d : DFrac)
    (hn : natNormalized xs) :
    {{ (p ↦ x ∗ x ↦*{d} xs : IProp GF) }}
      (testOne p x.len)
    {{ RET #(decide (natValue xs = 1)); p ↦ x ∗ x ↦*{d} xs }} := by
  iintro %Φ ⟨Hp, Hx⟩ HΦ
  ihave %hl := ownSlice_len $$ Hx
  unfold testOne
  wp_if_destruct
  · obtain ⟨w,rfl⟩ := List.length_eq_one_iff.mp (show xs.length = 1 by word)
    rw [ite_eq_left (by word)]
    wp_apply wp_load_slice_index x (sint.Z (W64 0)) [w] d w (by decide) $$ [Hx] as Hx
    · iframe; ipureintro; rfl
    simp only [is_one_word _ hn, List.cons.injEq, and_true]
    iapply HΦ; iframe
  have h : natValue xs ≠ 1 := by
    rw [Ne, is_one_word _ hn]; intro he
    simp only [he, List.length_cons, List.length_nil] at hl
    word
  rw [decide_eq_false h]
  iapply HΦ; iframe

end Perennial.math.big
