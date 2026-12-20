/- Fractional ownership of a big.Int and its backing array. -/
module

public import Perennial.Proof.math.big.Operand

@[expose] public section

noncomputable section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

instance ownInt_dfractional (p : Loc) (z : Int) :
    DFractional (fun d => ownInt (GF := GF) p z d) := by
  constructor
  · intro d e
    unfold ownInt
    constructor
    · iintro ⟨%a, %xs, Ha, Hx, Hc, %h⟩
      icases ((typedPointsto_dfractional _ _).dfractional d e).1 $$ Ha with ⟨Ha, Hb⟩
      icases ((ownSlice_dfractional _ _).dfractional d e).1 $$ Hx with ⟨Hx, Hy⟩
      icases ((ownSliceCap_dfractional _).dfractional d e).1 $$ Hc with ⟨Hc, Hd⟩
      isplitl [Ha Hx Hc] <;> iexists a, xs <;> iframe <;> ipureintro <;> exact h
    · iintro ⟨⟨%a, %xs, Ha, Hx, Hc, %h⟩, %b, %ys, Hb, Hy, Hd, -⟩
      icases typedPointsto_agree_wand _ _ _ _ _ $$ Ha [Hb] with %hab
      · iexact Hb
      subst b
      icases ownSlice_agree _ _ _ _ _ $$ Hx [Hy] with %he
      · iexact Hy
      subst ys
      iexists a, xs
      ihave Ha := ((typedPointsto_dfractional _ _).dfractional d e).2 $$ [$Ha $Hb]
      ihave Hx := ((ownSlice_dfractional _ _).dfractional d e).2 $$ [$Hx $Hy]
      ihave Hc := ((ownSliceCap_dfractional _).dfractional d e).2 $$ [$Hc $Hd]
      iframe; ipureintro; exact h
  · unfold ownInt; infer_instance
  · intro d
    unfold ownInt
    iintro ⟨%a, %xs, Ha, Hx, Hc, %h⟩
    imod (typedPointsto_dfractional _ _).dfractional_persist d $$ Ha with Ha
    imod (ownSlice_dfractional _ _).dfractional_persist d $$ Hx with Hx
    imod (ownSliceCap_dfractional _).dfractional_persist d $$ Hc with Hc
    imodintro; iexists a, xs; iframe; ipureintro; exact h

instance ownInt_as_dfractional (p : Loc) (z : Int) (d : DFrac) :
    AsDFractional (ownInt (GF := GF) p z d) (fun e => ownInt p z e) d :=
  ⟨.rfl, ownInt_dfractional p z⟩

instance ownInt_persistent (p : Loc) (z : Int) :
    Persistent (ownInt (GF := GF) p z .discard) :=
  (ownInt_dfractional p z).dfractional_persistent

theorem ownInt_half (p : Loc) (z : Int) :
    (ownInt p z : IProp GF) ⊣⊢
      ownInt p z (.own (1 : Qp).half) ∗ ownInt p z (.own (1 : Qp).half) := by
  rw [dfrac_own_half_half 1]
  exact (ownInt_dfractional _ _).dfractional _ _

theorem ownInt_agree (p : Loc) (x y : Int) (d e : DFrac) :
    (ownInt p x d ∗ ownInt p y e : IProp GF) ⊢ ⌜x = y⌝ := by
  unfold ownInt
  iintro ⟨⟨%a, %xs, Ha, Hx, -, %h⟩, %b, %ys, Hb, Hy, -, %k⟩
  ihave %hab := typedPointsto_agree_wand _ _ _ _ _ $$ Ha Hb
  subst b
  ihave %he := ownSlice_agree _ _ _ _ _ $$ Hx Hy
  subst ys
  ipureintro; exact h.1.trans k.1.symm

instance ownInt_fractional (p : Loc) (z : Int) :
    Fractional (fun q => ownInt (GF := GF) p z (.own q)) :=
  fractional_of_dfractional (fun d => ownInt p z d)

instance ownInt_as_fractional (p : Loc) (z : Int) (q : Qp) :
    AsFractional (ownInt (GF := GF) p z (.own q)) ioΦ (fun q => ownInt p z (.own q)) ioq q :=
  ⟨.rfl, ownInt_fractional p z⟩

instance ownInt_combine_sep_gives (p : Loc) (x y : Int) (d e : DFrac) :
    CombineSepGives (ownInt p x d : IProp GF) (ownInt p y e) iprop(⌜x = y⌝) where
  combine_sep_gives := by
    iintro H
    ihave %h := ownInt_agree p x y d e $$ H
    imodintro; ipureintro; exact h

instance (priority := low) ownInt_combine_sep_as (p : Loc) (x y : Int) (d e : DFrac) :
    CombineSepAs (ownInt p x d : IProp GF) (ownInt p y e) (ownInt p x (d • e)) where
  combine_sep_as := by
    iintro ⟨Hx, Hy⟩
    ihave %h := ownInt_agree p x y d e $$ [$Hx $Hy]
    subst y
    iapply ((ownInt_dfractional p x).dfractional d e).2
    iframe

theorem ownInt_not_null (p : Loc) (x : Int) (d : DFrac := .own 1) :
    (ownInt p x d : IProp GF) ⊢ ⌜p ≠ null⌝ := by
  unfold ownInt
  iintro ⟨%v, %ws, Hp, -⟩
  iapply typedPointsto_not_null $$ Hp

theorem ownInt_ne_frac (p q : Loc) (x y : Int) (d : DFrac) :
    (ownInt p x ∗ ownInt q y d : IProp GF) ⊢ ⌜p ≠ q⌝ := by
  by_cases h : p = q
  · subst q
    unfold ownInt
    iintro ⟨⟨%a, %ws, Hp, -⟩, %b, %vs, Hq, -⟩
    ihave Hp := typedPointsto_split _ _ _ $$ Hp
    ihave Hq := typedPointsto_split _ _ _ $$ Hq
    simp only [TypedPointsto.typedPointstoDef]
    icases Hp with ⟨Hp, -⟩
    icases Hq with ⟨Hq, -⟩
    simp only [typedPointsto_unseal, typedPointstoWrap, typedPointstoDef_heap]
    icases Hp with ⟨Hp, -⟩
    icases Hq with ⟨Hq, -⟩
    icombine Hp Hq gives %hc
    exact absurd (DFrac.valid_own_op hc.1) (by simp)
  iintro _
  ipureintro; exact h

/-- The receiver is writable. Each occurrence of a separate input needs
a read share, even when both arguments refer to the same integer. -/
def fracInputs (p q r : Loc) (z x y : Int) (d e : DFrac) : IProp GF :=
  iprop(ownInt p z ∗ (if p = q then iprop(⌜z = x⌝) else ownInt q x d) ∗
    (if p = r then iprop(⌜z = y⌝) else ownInt r y e))

def fracKept (p q r : Loc) (x y : Int) (d e : DFrac) : IProp GF :=
  iprop((if p = q then iprop(True) else ownInt q x d) ∗
    (if p = r then iprop(True) else ownInt r y e))

abbrev fracBinary (name : GoString) (op : Int → Int → Int) : Prop :=
  ∀ (p q r : Loc) (z x y : Int) (d e : DFrac),
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ fracInputs p q r z x y d e }}
      (App (App (Val (p @!! go.GoType.PointerType Int'.ty @!! name)) (Val #q)) (Val #r))
    {{ RET #p; ownInt p (op x y) ∗ fracKept p q r x y d e }}

omit [GooseSemantics] in
/-- Expose the two fields for loads and reassemble the same share afterwards. -/
theorem readIntHeader (p : Loc) (a : Int') (d : DFrac) :
    (p ↦{d} a : IProp GF) ⊢
      p.[Int', go!"neg"] ↦{d} a.neg' ∗ p.[Int', go!"abs"] ↦{d} a.abs' ∗
      (p.[Int', go!"neg"] ↦{d} a.neg' -∗ p.[Int', go!"abs"] ↦{d} a.abs' -∗ p ↦{d} a) := by
  iintro Hp
  ihave %hp := typedPointsto_not_null $$ Hp
  ihave Hp := typedPointsto_split _ _ _ $$ Hp
  simp only [TypedPointsto.typedPointstoDef]
  icases Hp with ⟨Hn, Ha, -⟩
  iframe Hn Ha
  iintro Hn Ha
  iapply typedPointsto_combine _ _ _ hp
  simp only [TypedPointsto.typedPointstoDef]
  iframe

omit [GooseExts] [GooseSemantics] [GooseInterp] go_gctx in
theorem split_share (d : DFrac) : ∃ e : DFrac, d = e • e := by
  cases d with
  | own q => exact ⟨_, dfrac_own_half_half q⟩
  | discard => exact ⟨.discard, rfl⟩
  | ownDiscard q =>
    refine ⟨.ownDiscard q.half, ?_⟩
    change DFrac.ownDiscard q = DFrac.ownDiscard (q.half + q.half)
    rw [Qp.half_add_half]

end Perennial.math.big
