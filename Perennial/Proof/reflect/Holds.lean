/-
The vocabulary of the specs of `reflect.Value`s of structs and maps:

* `Value.holds v T dq x`: `v` is a `Value` of type `T` holding `x`, directly or in a variable.
* `fieldFlag`: the flag that Go's `Value.Field` gives.
* `ownMapEntry`: the `Value`s of the key and the element of an entry of a map.
-/
module

public import Perennial.Proof.reflect.Values
public import Perennial.Proof.reflect.FlagRo

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace reflect

/-! ## Fields -/

/-- The flag of the field `fd`, of kind `k`, of a struct whose `Value` has the flag `f`: `f`'s bits
`flagStickyRO` (32), `flagIndir` (128) and `flagAddr` (256), and for a field that is not exported
(`ex`) also `flagEmbedRO` (64) if it is embedded, else `flagStickyRO`. -/
def fieldFlag (f : w64) (fd : go.field_decl) (ex : Bool) (k : Nat) : w64 :=
  f &&& W64 416 ||| W64 k |||
    (if ex then W64 0 else if go.isEmbeddedField fd then W64 64 else W64 32)

theorem and_or_or_and (a b c d m : w64) :
    (a &&& b ||| c ||| d) &&& m = a &&& (b &&& m) ||| c &&& m ||| d &&& m := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.getLsbD i <;> cases d.getLsbD i <;>
    cases m.getLsbD i <;> rfl

/-- The bits of `fieldFlag`: the kind; not a method value; `f`'s `flagIndir` and `flagAddr`; and
whether it is read-only (`flagRo`). -/
theorem fieldFlag_bits (f : w64) (fd : go.field_decl) (ex : Bool) (k : Nat) (hk : k < 27) :
    fieldFlag f fd ex k &&& W64 31 = W64 k ∧ fieldFlag f fd ex k &&& W64 512 = W64 0 ∧
    fieldFlag f fd ex k &&& W64 384 = f &&& W64 384 ∧
    flagRo (fieldFlag f fd ex k) = if ex then f &&& W64 32 else W64 32 := by
  have hb : ∀ k : Nat, k < 27 → W64 k &&& W64 31 = W64 k ∧ W64 k &&& W64 512 = W64 0 ∧
      W64 k &&& W64 384 = W64 0 ∧ W64 k &&& W64 96 = W64 0 := by decide
  obtain ⟨h1, h2, h3, h4⟩ := hb k hk
  have hz : ∀ x : w64, x &&& W64 0 = W64 0 := fun x => BitVec.and_zero
  have ho : ∀ x : w64, x ||| W64 0 = x := fun x => BitVec.or_zero
  have hl : ∀ x : w64, W64 0 ||| x = x := fun x => BitVec.zero_or
  have hf : f &&& W64 32 = W64 0 ∨ f &&& W64 32 = W64 32 := by
    rw [show W64 32 = BitVec.twoPow 64 5 by decide, BitVec.and_twoPow]
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  unfold fieldFlag flagRo
  simp only [and_or_or_and, h1, h2, h3, h4, show W64 416 &&& W64 31 = W64 0 by decide,
    show W64 416 &&& W64 512 = W64 0 by decide, show W64 416 &&& W64 384 = W64 384 by decide,
    show W64 416 &&& W64 96 = W64 32 by decide, hz, ho, hl]
  cases ex <;> cases go.isEmbeddedField fd <;> rcases hf with hf | hf <;>
    simp only [hf, Bool.false_eq_true, ↓reduceIte] <;> refine ⟨?_, ?_, ?_, ?_⟩ <;>
    first
      | decide
      | (rw [show (W64 0 &&& W64 31 : w64) = W64 0 by decide, ho])
      | (rw [show (W64 32 &&& W64 31 : w64) = W64 0 by decide, ho])
      | (rw [show (W64 64 &&& W64 31 : w64) = W64 0 by decide, ho])
      | (rw [show (W64 0 &&& W64 384 : w64) = W64 0 by decide, ho])
      | (rw [show (W64 32 &&& W64 384 : w64) = W64 0 by decide, ho])
      | (rw [show (W64 64 &&& W64 384 : w64) = W64 0 by decide, ho])

/-- A type whose values an interface stores in its data word is neither an interface nor untyped
`nil`. -/
theorem not_interface_of_direct [GooseExts] [GoLocalContext] [GoGlobalContext]
    [GoSemanticsFunctions] {n : Nat} {T : go.GoType} (h : directIfaceN n T = some true) :
    go.isInterfaceType (_root_.Perennial.underlying T) = false ∧
      go.isUntypedNil (_root_.Perennial.underlying T) = false := by
  cases n with
  | zero => cases h
  | succ n =>
    simp only [directIfaceN, notLayoutModelled_of_directIfaceN h, Bool.false_eq_true,
      ↓reduceIte] at h
    generalize _root_.Perennial.underlying T = u at *
    have hN : go.kindOf (go.Named go!"untyped nil" []) = none := by
      simp [go.kindOf, List.find?, go.bool, go.int, go.int8, go.int16, go.int32, go.int64, go.uint,
        go.uint8, go.uint16, go.uint32, go.uint64, go.uintptr, go.float32, go.float64,
        go.complex64, go.complex128, go.string, «unsafe».Pointer]
    constructor
    · cases u <;> first | rfl | (simp [go.kindOf, directKind] at h)
    · cases hn : go.isUntypedNil u
      · rfl
      · exfalso
        unfold go.isUntypedNil at hn
        split at hn
        · obtain rfl := of_decide_eq_true hn
          simp only [hN, Option.map_none] at h
          cases h
        · cases hn

section holds
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- `v` is a `Value` of the type `T`, with `T`'s kind and not a method value, that holds `x`:
* directly (`flagIndir` unset), for a type whose values an interface stores in its data word;
* or in a variable `q` holding `x` (`flagIndir`), owned with the fraction `dq`. -/
def Value.holds {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V] (v : Value) (T : go.GoType)
    (dq : DFrac) (x : V) : IProp GF :=
  iprop(⌜v.typ_' = go.tok T ∧ (∃ k, go.kindOf (_root_.Perennial.underlying T) = some k ∧
        v.flag' &&& W64 31 = W64 k) ∧
      v.flag' &&& W64 512 = W64 0⌝ ∗
    (⌜(∃ n, directIfaceN n T = some true) ∧ v.flag' &&& W64 128 = W64 0 ∧
        v.ptr' = interface.mkOk T #x⌝ ∨
      ∃ q : Loc, ⌜v.flag' &&& W64 128 ≠ W64 0 ∧ v.ptr' = interface.mkOk (go.PointerType T) #q⌝ ∗
        q ↦{dq} x))

/-- The type, the kind and the method bit of a `Value` of a type of kind `k`. -/
theorem Value.holds_kind {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V] {v : Value}
    {T u : go.GoType} [T ↓u u] {k : Nat} (hk : go.kindOf u = some k) {dq : DFrac} {x : V} :
    v.holds (GF := GF) T dq x ⊢
      ⌜v.typ_' = go.tok T ∧ v.flag' &&& W64 31 = W64 k ∧ v.flag' &&& W64 512 = W64 0⌝ := by
  unfold Value.holds
  iintro ⟨%h, _⟩
  ipureintro
  obtain ⟨h1, ⟨k', hk', h2⟩, h3⟩ := h
  rw [go.is_underlying (t := T), hk] at hk'
  cases hk'
  exact ⟨h1, h2, h3⟩

end holds

section entries
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable {K V : Type} [ZeroVal K] [ZeroVal V]
variable [TypedPointsto (GF := GF) K] [TypedPointsto (GF := GF) V]

/-- The `Value`s of the entry `e` of a map whose `Value` has the flag `f` hold its key, of type
`Kt`, and its element, of type `Vt`: copies, so not addressable, and read-only if the map's
`Value` is (`flagRo`). -/
def ownMapEntry (Kt Vt : go.GoType) (f : w64) (dqk dqv : DFrac) (e : MapEntry K V Value) : IProp GF :=
  iprop(e.keyH.holds Kt dqk e.key ∗ e.elemH.holds Vt dqv e.elem ∗
    ⌜e.keyH.flag' &&& W64 352 = flagRo f ∧ e.elemH.flag' &&& W64 352 = flagRo f⌝)

end entries

end reflect

end Perennial
