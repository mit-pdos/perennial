/-
Laws of `Value.holds` (`Holds.lean`): what a `Value` holds is read-only for good once its variable
is; two descriptions of one `Value` agree; and a `Value` of a type that an interface stores
indirectly holds a variable, as the getters' specs (`Value.isIndirect`) take it.
-/
module

public import Perennial.Proof.reflect.Holds

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace reflect

section kinds
variable [GooseExts] [GoLocalContext] [go_gctx : GoGlobalContext] [GoSemanticsFunctions]

/-- A type of a kind other than `Interface` is not an interface, nor untyped `nil`. -/
theorem not_interface_of_kind {u : go.GoType} {k : Nat} (hk : go.kindOf u = some k)
    (h20 : k ≠ 20) : go.isInterfaceType u = false ∧ go.isUntypedNil u = false := by
  have hN : go.kindOf (go.Named go!"untyped nil" []) = none := by
    simp [go.kindOf, List.find?, go.bool, go.int, go.int8, go.int16, go.int32, go.int64, go.uint,
      go.uint8, go.uint16, go.uint32, go.uint64, go.uintptr, go.float32, go.float64,
      go.complex64, go.complex128, go.string, «unsafe».Pointer]
  constructor
  · cases u <;> first | rfl | (simp [go.kindOf] at hk; omega)
  · cases hn : go.isUntypedNil u
    · rfl
    · exfalso
      unfold go.isUntypedNil at hn
      split at hn
      · obtain rfl := of_decide_eq_true hn
        rw [hN] at hk
        cases hk
      · cases hn

/-- A conversion from a type of a kind other than `Pointer` reads no other type's layout. -/
theorem convertExposed_of_kind {T u : go.GoType} [T ↓u u] [hm : go.NotLayoutModelled T] {k : Nat}
    (hk : go.kindOf u = some k) (h22 : k ≠ 22) : go.convertExposed T = false := by
  have hu : _root_.Perennial.underlying T = u := go.is_underlying
  simp only [go.convertExposed, hu, hm.not_layout_modelled, Bool.false_or]
  split
  · simp [go.kindOf] at hk; omega
  · rfl

end kinds

section holds
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V]

instance Value.holds_persistent (v : Value) (T : go.GoType) (x : V) :
    Persistent (v.holds (GF := GF) T DFrac.discard x) := by
  unfold Value.holds; infer_instance

/-- What `v` holds can be made read-only for good. -/
theorem Value.holds_persist (v : Value) (T : go.GoType) (dq : DFrac) (x : V) :
    v.holds (GF := GF) T dq x ⊢ |==> v.holds T DFrac.discard x := by
  unfold Value.holds
  iintro ⟨%h, H⟩
  icases H with (%hd | ⟨%q, %hq, Hq⟩)
  · imodintro
    isplitr
    · ipureintro; exact h
    ileft; ipureintro; exact hd
  · imod (typedPointsto_dfractional q x).dfractional_persist dq $$ Hq with Hq
    imodintro
    isplitr
    · ipureintro; exact h
    iright
    iexists q
    isplitr
    · ipureintro; exact hq
    iexact Hq

/-- A `Value` holds one thing. -/
theorem Value.holds_agree [go.IntoValInj V] (v : Value) (T : go.GoType) (dq1 dq2 : DFrac)
    (x y : V) : v.holds (GF := GF) T dq1 x ⊢ v.holds T dq2 y -∗ ⌜x = y⌝ := by
  unfold Value.holds
  iintro ⟨-, H1⟩ ⟨-, H2⟩
  icases H1 with (%h1 | ⟨%q1, %h1, H1⟩) <;> icases H2 with (%h2 | ⟨%q2, %h2, H2⟩)
  · ipureintro
    have h := h1.2.2.symm.trans h2.2.2
    simp only [interface.mkOk, GoInterface.ok.injEq, GoInterfaceOk.mk.injEq, true_and] at h
    exact go.intoVal_inj h
  · exfalso; exact h2.1 h1.2.1
  · exfalso; exact h1.1 h2.2.1
  · have h := h1.2.symm.trans h2.2
    simp only [interface.mkOk, GoInterface.ok.injEq, GoInterfaceOk.mk.injEq, true_and] at h
    obtain rfl := go.intoVal_inj h
    iapply typedPointsto_agree_wand $$ H1 H2

/-- A `Value` of a type `T` of a kind that an interface stores indirectly holds a variable. -/
theorem Value.holds_indirect {T u : go.GoType} [T ↓u u] [go.NotLayoutModelled T] {k : Nat}
    (hk : go.kindOf u = some k) (h17 : k ≠ 17) (h25 : k ≠ 25) (hd : directKind k = false)
    (v : Value) (dq : DFrac) (x : V) :
    v.holds (GF := GF) T dq x ⊢ ∃ q : Loc,
      ⌜v.typ_' = go.tok T ∧ Value.isIndirect v (W64 k) T q ∧ v.flag' &&& W64 512 = W64 0 ∧
        v.flag' ≠ W64 0⌝ ∗ q ↦{dq} x ∗ (q ↦{dq} x -∗ v.holds T dq x) := by
  unfold Value.holds
  iintro ⟨%h, H⟩
  obtain ⟨h1, ⟨k', hk', h2⟩, h3⟩ := h
  have hu : _root_.Perennial.underlying T = u := go.is_underlying
  have hkk : k' = k := by
    have h' := hk'
    rw [show _root_.Perennial.underlying T = u from hu, hk] at h'
    exact (Option.some.inj h').symm
  subst hkk
  icases H with (%hdir | ⟨%q, %hq, Hq⟩)
  · exfalso
    obtain ⟨⟨n, hn⟩, -⟩ := hdir
    cases n with
    | zero => cases hn
    | succ n =>
      rw [directIfaceN_of_kind (t := T) (u := u) n hk h17 h25, hd] at hn
      cases hn
  · iexists q
    isplitr
    · ipureintro
      refine ⟨h1, ⟨hq.2, h2⟩, h3, fun h0 => ?_⟩
      apply hq.1
      rw [h0]; exact BitVec.zero_and
    iframe Hq
    iintro Hq
    isplitr
    · ipureintro; exact ⟨h1, ⟨k', hk', h2⟩, h3⟩
    iright
    iexists q
    isplitr
    · ipureintro; exact hq
    iexact Hq

/-- A `Value` as `ValueOf`, `Zero` and `MakeSlice` return it (`valueOfRepr`) holds its value, with
the full fraction of its variable if it has one, and is not read-only. -/
theorem valueOfRepr_holds {T : go.GoType} {k : Nat}
    (hk : go.kindOf (_root_.Perennial.underlying T) = some k) (v : Value) (x : V) :
    valueOfRepr (GF := GF) v T k x ⊢
      ⌜v.flag' &&& W64 96 = W64 0⌝ ∗ v.holds T (DFrac.own 1) x := by
  have hb : ∀ k : Nat, k < 27 →
      W64 k &&& W64 31 = W64 k ∧ (W64 k ||| W64 128) &&& W64 31 = W64 k ∧
      W64 k &&& W64 512 = W64 0 ∧ (W64 k ||| W64 128) &&& W64 512 = W64 0 ∧
      W64 k &&& W64 128 = W64 0 ∧ (W64 k ||| W64 128) &&& W64 128 ≠ W64 0 ∧
      W64 k &&& W64 96 = W64 0 ∧ (W64 k ||| W64 128) &&& W64 96 = W64 0 := by decide
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hb k (kindOf_lt hk)
  unfold valueOfRepr Value.holds
  iintro (⟨%hd, %hv⟩ | ⟨%q, ⟨%hd, %hv⟩, Hq⟩)
  · subst hv
    isplitr
    · ipureintro; exact h7
    isplitr
    · ipureintro; exact ⟨rfl, ⟨k, hk, h1⟩, h3⟩
    ileft; ipureintro
    exact ⟨hd, h5, rfl⟩
  · subst hv
    isplitr
    · ipureintro; exact h8
    isplitr
    · ipureintro; exact ⟨rfl, ⟨k, hk, h2⟩, h4⟩
    iright
    iexists q
    isplitr
    · ipureintro; exact ⟨h6, rfl⟩
    iexact Hq

/-- The addressable `Value` of a variable `p : *T` (`reflElem`, as `Elem()` and `Index` return)
holds what the variable holds, and is not read-only. -/
theorem reflElem_holds {T : go.GoType} {v : Value} {p : Loc} (h : reflElem v T p) (dq : DFrac)
    (x : V) :
    p ↦{dq} x ⊢ (⌜v.flag' &&& W64 96 = W64 0⌝ ∗ v.holds T dq x : IProp GF) := by
  have hb : ∀ k : Nat, k < 27 →
      (W64 k ||| W64 128 ||| W64 256) &&& W64 31 = W64 k ∧
      (W64 k ||| W64 128 ||| W64 256) &&& W64 512 = W64 0 ∧
      (W64 k ||| W64 128 ||| W64 256) &&& W64 128 ≠ W64 0 ∧
      (W64 k ||| W64 128 ||| W64 256) &&& W64 96 = W64 0 := by decide
  obtain ⟨k, hk, hv⟩ := h
  obtain ⟨h1, h2, h3, h4⟩ := hb k (kindOf_lt hk)
  subst hv
  unfold Value.holds
  iintro Hp
  isplitr
  · ipureintro; exact h4
  isplitr
  · ipureintro; exact ⟨rfl, ⟨k, hk, h1⟩, h2⟩
  iright
  iexists p
  isplitr
  · ipureintro; exact ⟨h3, rfl⟩
  iexact Hp

end holds

end reflect

end Perennial
