/-
The slice points-to `s ↦*{dq} vs`
(`ownSlice`), the capacity predicate `ownSliceCap V s dq`, lemmas for
splitting/combining slices, and specs for the slice built-ins (`len`, `cap`,
`make`, `copy`, `clear`, `append`, indexing, slice literals, `for range`).
-/
module

public import Perennial.Golang.Theory.Array
public import Perennial.Golang.Theory.Loop
public import Perennial.Golang.Theory.TacticsSimp
public import Perennial.Golang.Theory.Auto
public import Perennial.Golang.Theory.Assume
public import Perennial.Golang.Defn.Slice
public import Perennial.GooseLang.IPersist
public import Perennial.Std.List

@[expose] public section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode BigSepL

/-! ## Definitions -/

noncomputable section defns
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [GoSemanticsFunctions] [preSem : go.PreSemantics]

/-- A nil slice has no backing array (its pointer is null), so it cannot satisfy
an array typed points-to. Thus `ownSlice` is a disjunction: either the slice
is nil and the list is empty, or there is a backing array. `ownSlice` is meant
to serve as precondition for slice-related built-in operations. This matches
Go's guarantee that nil slices are valid empty slices for all built-in
operations. -/
def ownSliceDef {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V]
    (s : GoSlice) (vs : List V) (dq : DFrac) : IProp GF :=
  iprop(⌜s = slice.nil ∧ vs = []⌝ ∨
    (typedPointsto s.ptr (array.mk (sint.Z s.len) vs) dq ∗ ⌜sint.Z s.len ≤ sint.Z s.cap⌝))

@[irreducible] def ownSlice {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V]
    (s : GoSlice) (vs : List V) (dq : DFrac) : IProp GF :=
  ownSliceDef s vs dq

theorem ownSlice_unseal : @ownSlice = @ownSliceDef := by
  funext; with_unfolding_all rfl

/-- The capacity of a slice: the elements past its length up to its capacity,
with arbitrary values. -/
def ownSliceCapDef (V : Type) [ZeroVal V] [TypedPointsto (GF := GF) V]
    (s : GoSlice) (dq : DFrac) : IProp GF :=
  iprop(⌜sliceIndexRef V (sint.Z s.len) s = null ∧ 0 ≤ sint.Z s.len ∧ s.len = s.cap⌝ ∨
    (⌜0 ≤ sint.Z s.len ∧ sint.Z s.len ≤ sint.Z s.cap⌝ ∗
    -- The capacity buffer has arbitrary values, which is often desirable, but
    -- there are some niche cases where code could be aware of the contents of
    -- the capacity (for example, when sub-slicing from a larger slice) -
    -- actually taking advantage of that seems questionable though.
     ∃ (a : GoArray V (sint.Z s.cap - sint.Z s.len)),
       typedPointsto (sliceIndexRef V (sint.Z s.len) s) a dq))

@[irreducible] def ownSliceCap (V : Type) [ZeroVal V] [TypedPointsto (GF := GF) V]
    (s : GoSlice) (dq : DFrac) : IProp GF :=
  ownSliceCapDef V s dq

theorem ownSliceCap_unseal : @ownSliceCap = @ownSliceCapDef := by
  funext; with_unfolding_all rfl

end defns

/-- `s ↦*{dq} vs`: the slice `s` holds the elements `vs`. -/
scoped notation:50 s:50 " ↦*{" dq "} " vs:50 => ownSlice s vs dq
/-- `s ↦* vs`: the slice `s` holds `vs`, with full ownership. -/
scoped notation:50 s:50 " ↦* " vs:50 => ownSlice s vs (DFrac.own 1)
/-- `s ↦*□ vs`: persistent slice points-to. -/
scoped notation:50 s:50 " ↦*□ " vs:50 => ownSlice s vs DFrac.discard

/-! ## Pure lemmas about `slice.slice` -/

section pure
variable [GooseExts] [GoLocalContext] [GoGlobalContext] [GoSemanticsFunctions] [go.PreSemantics]
variable {V : Type}

theorem slice_to_full_slice (s : GoSlice) (low high : w64) :
    slice.slice s V low high = slice.fullSlice s V low high s.cap := rfl

/-- Introduce a `slice.slice` for lemmas that require it. -/
theorem slice_slice_trivial (s : GoSlice) :
    s = slice.slice s V (W64 0) s.len := by
  obtain ⟨p, l, c⟩ := s
  simp only [slice.slice, sliceIndexRef]
  have : sint.Z (W64 0) = 0 := rfl
  rw [this, go.arrayIndexRef_0]
  congr 1 <;> simp

theorem slice_slice (s : GoSlice) (low high low' high' : w64)
    (hoverflow : 0 ≤ sint.Z low + sint.Z low' ∧ sint.Z low + sint.Z low' < 2 ^ 63) :
    slice.slice (slice.slice s V low high) V low' high' =
      slice.slice s V (low + low') (low + high') := by
  simp only [slice.slice, sliceIndexRef]
  rw [← go.arrayIndexRef_add]
  have : sint.Z (low + low') = sint.Z low + sint.Z low' := by word
  rw [this]
  congr 1 <;> bv_omega

/-- Slicing a prefix `s[0:high]` again is slicing `s`. -/
theorem slice_slice_zero (s : GoSlice) (high low' high' : w64) (h : 0 ≤ sint.Z low') :
    slice.slice (slice.slice s V (W64 0) high) V low' high' = slice.slice s V low' high' := by
  rw [slice_slice s (W64 0) high low' high' ⟨by word, by word⟩,
    show W64 0 + low' = low' by word, show W64 0 + high' = high' by word]

/-- The length and capacity of a prefix `s[0:high]`. -/
theorem slice_prefix_len (s : GoSlice) (high : w64) :
    (slice.slice s V (W64 0) high).len = high ∧ (slice.slice s V (W64 0) high).cap = s.cap := by
  simp only [slice.slice]; constructor <;> word

end pure

/-! ## Lemmas -/

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [GoSemanticsFunctions] [preSem : go.PreSemantics]
variable {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V]

theorem ownSlice_nil (dq : DFrac) : ⊢ (slice.nil ↦*{dq} ([] : List V) : IProp GF) := by
  rw [ownSlice_unseal]; unfold ownSliceDef
  ileft; ipureintro; exact ⟨rfl, rfl⟩

theorem ownSlice_empty (dq : DFrac) (s : GoSlice) (hlen : sint.Z s.len = 0)
    (hcap : 0 ≤ sint.Z s.cap) :
    typedPointsto (GF := GF) s.ptr (array.mk 0 ([] : List V)) dq ⊢ s ↦*{dq} ([] : List V) := by
  rw [ownSlice_unseal]; unfold ownSliceDef
  iintro H
  iright
  rw [hlen]
  iframe H
  ipureintro; omega

include preSem in
theorem ownSliceCap_empty (s : GoSlice) (hcap : s.len = s.cap) (hlen : 0 ≤ sint.Z s.len) :
    ⊢ ownSliceCap (GF := GF) V s (DFrac.own 1) := by
  rw [ownSliceCap_unseal]; unfold ownSliceCapDef
  by_cases h : sliceIndexRef V (sint.Z s.len) s = null
  · ileft; ipureintro; exact ⟨h, hlen, hcap⟩
  · iright
    isplit
    · ipureintro; rw [hcap] at hlen ⊢; omega
    · have : sint.Z s.cap - sint.Z s.len = 0 := by rw [hcap]; omega
      rw [this]
      iexists array.mk 0 []
      iapply array_empty _ _ h

theorem ownSlice_len (s : GoSlice) (dq : DFrac) (vs : List V) :
    (s ↦*{dq} vs : IProp GF) ⊢ ⌜vs.length = sint.nat s.len ∧ 0 ≤ sint.Z s.len⌝ := by
  rw [ownSlice_unseal]; unfold ownSliceDef
  iintro (%H | ⟨H, %_⟩)
  · obtain ⟨rfl, rfl⟩ := H
    ipureintro; simp [slice.nil]; rfl
  · icases array_len _ _ _ _ $$ H with %Hlen
    ipureintro; constructor <;> word

theorem ownSlice_agree (s : GoSlice) (dq1 dq2 : DFrac) (vs1 vs2 : List V) :
    (s ↦*{dq1} vs1 : IProp GF) ⊢ s ↦*{dq2} vs2 -∗ ⌜vs1 = vs2⌝ := by
  rw [ownSlice_unseal]; unfold ownSliceDef
  iintro (%H1 | ⟨Hs1, %_⟩) (%H2 | ⟨Hs2, %_⟩)
  · ipureintro; rw [H1.2, H2.2]
  · icases typedPointsto_not_null _ _ _ $$ Hs2 with %Hnn
    exact absurd (by rw [H1.1]; rfl) Hnn
  · icases typedPointsto_not_null _ _ _ $$ Hs1 with %Hnn
    exact absurd (by rw [H2.1]; rfl) Hnn
  · icombine Hs1 Hs2 gives %Heq
    ipureintro
    exact congrArg GoArray.arr Heq

instance ownSlice_persistent (s : GoSlice) (vs : List V) :
    Persistent (s ↦*□ vs : IProp GF) := by
  rw [ownSlice_unseal]; unfold ownSliceDef; infer_instance

instance ownSlice_timeless (s : GoSlice) (dq : DFrac) (vs : List V) :
    Timeless (s ↦*{dq} vs : IProp GF) := by
  rw [ownSlice_unseal]; unfold ownSliceDef; infer_instance

instance ownSlice_dfractional (s : GoSlice) (vs : List V) :
    DFractional (fun dq => (s ↦*{dq} vs : IProp GF)) := by
  rw [ownSlice_unseal]; unfold ownSliceDef
  constructor
  · intro dq1 dq2
    constructor
    · iintro (%H | ⟨H, %Hl⟩)
      · isplitl [] <;> (ileft; ipureintro; exact H)
      · icases ((typedPointsto_dfractional _ _).dfractional dq1 dq2).1 $$ H with ⟨H1, H2⟩
        isplitl [H1]
        · iright; iframe H1; ipureintro; exact Hl
        · iright; iframe H2; ipureintro; exact Hl
    · iintro ⟨(%H1 | ⟨H1, %Hl⟩), (%H2 | ⟨H2, %Hl2⟩)⟩
      · ileft; ipureintro; exact H1
      · icases typedPointsto_not_null _ _ _ $$ H2 with %Hnn
        exact absurd (by rw [H1.1]; rfl) Hnn
      · icases typedPointsto_not_null _ _ _ $$ H1 with %Hnn
        exact absurd (by rw [H2.1]; rfl) Hnn
      · iright
        isplitl [H1 H2]
        · iapply ((typedPointsto_dfractional _ _).dfractional dq1 dq2).2
          iframe H1 H2
        · ipureintro; exact Hl
  · infer_instance
  · intro dq
    iintro (%H | ⟨H, %Hl⟩)
    · imodintro; ileft; ipureintro; exact H
    · imod (typedPointsto_dfractional _ _).dfractional_persist dq $$ H with H
      imodintro; iright; iframe H; ipureintro; exact Hl

instance ownSlice_as_dfractional (s : GoSlice) (dq : DFrac) (vs : List V) :
    AsDFractional (s ↦*{dq} vs : IProp GF) (fun dq => s ↦*{dq} vs) dq :=
  ⟨.rfl, ownSlice_dfractional s vs⟩

instance ownSlice_fractional (s : GoSlice) (vs : List V) :
    Fractional (fun q => (s ↦*{DFrac.own q} vs : IProp GF)) :=
  fractional_of_dfractional (fun dq => s ↦*{dq} vs)

instance ownSlice_as_fractional (s : GoSlice) (q : Qp) (vs : List V) :
    AsFractional (s ↦*{DFrac.own q} vs : IProp GF) ioΦ (fun q => s ↦*{DFrac.own q} vs) ioq q :=
  ⟨.rfl, ownSlice_fractional s vs⟩

instance ownSlice_combine_sep_gives (s : GoSlice) (dq1 dq2 : DFrac) (vs1 vs2 : List V) :
    CombineSepGives (s ↦*{dq1} vs1 : IProp GF) (s ↦*{dq2} vs2) iprop(⌜vs1 = vs2⌝) where
  combine_sep_gives := by
    iintro ⟨H1, H2⟩
    icases ownSlice_agree s dq1 dq2 vs1 vs2 $$ H1 H2 with %Heq
    imodintro; ipureintro; exact Heq

instance (priority := low) ownSlice_combine_sep_as (s : GoSlice) (dq1 dq2 : DFrac)
    (vs1 vs2 : List V) :
    CombineSepAs (s ↦*{dq1} vs1 : IProp GF) (s ↦*{dq2} vs2) (s ↦*{dq1 • dq2} vs1) where
  combine_sep_as := by
    iintro ⟨H1, H2⟩
    icases ownSlice_agree s dq1 dq2 vs1 vs2 $$ H1 [H2] with %Heq
    · iexact H2
    subst Heq
    iapply ((ownSlice_dfractional s vs1).dfractional dq1 dq2).2
    iframe H1 H2

instance ownSliceCap_persistent (s : GoSlice) :
    Persistent (ownSliceCap (GF := GF) V s DFrac.discard) := by
  rw [ownSliceCap_unseal]; unfold ownSliceCapDef; infer_instance

instance ownSliceCap_dfractional (s : GoSlice) :
    DFractional (fun dq => ownSliceCap (GF := GF) V s dq) := by
  rw [ownSliceCap_unseal]; unfold ownSliceCapDef
  constructor
  · intro dq1 dq2
    constructor
    · iintro (%H | ⟨%Hl, %a, H⟩)
      · isplitl [] <;> (ileft; ipureintro; exact H)
      · icases ((typedPointsto_dfractional _ _).dfractional dq1 dq2).1 $$ H with ⟨H1, H2⟩
        isplitl [H1]
        · iright; isplit; · ipureintro; exact Hl
          iexists a; iexact H1
        · iright; isplit; · ipureintro; exact Hl
          iexists a; iexact H2
    · iintro ⟨(%H1 | ⟨%Hl, %a1, H1⟩), (%H2 | ⟨%Hl2, %a2, H2⟩)⟩
      · ileft; ipureintro; exact H1
      · icases typedPointsto_not_null _ _ _ $$ H2 with %Hnn
        exact absurd H1.1 Hnn
      · icases typedPointsto_not_null _ _ _ $$ H1 with %Hnn
        exact absurd H2.1 Hnn
      · icombine H1 H2 gives %Heq
        subst Heq
        iright
        isplit
        · ipureintro; exact Hl
        iexists a1
        iapply ((typedPointsto_dfractional _ _).dfractional dq1 dq2).2
        iframe H1 H2
  · infer_instance
  · intro dq
    iintro (%H | ⟨%Hl, %a, H⟩)
    · imodintro; ileft; ipureintro; exact H
    · imod (typedPointsto_dfractional _ _).dfractional_persist dq $$ H with H
      imodintro; iright; isplit
      · ipureintro; exact Hl
      iexists a; iexact H

instance ownSliceCap_as_dfractional (s : GoSlice) (dq : DFrac) :
    AsDFractional (ownSliceCap (GF := GF) V s dq) (fun dq => ownSliceCap V s dq) dq :=
  ⟨.rfl, ownSliceCap_dfractional s⟩

theorem ownSlice_persist (s : GoSlice) (dq : DFrac) (vs : List V) :
    (s ↦*{dq} vs : IProp GF) ⊢ |==> s ↦*□ vs :=
  (ownSlice_dfractional s vs).dfractional_persist dq

instance ownSlice_update_to_persistent (s : GoSlice) (dq : DFrac) (vs : List V) :
    UpdateIntoPersistently (s ↦*{dq} vs : IProp GF) (s ↦*□ vs) :=
  dfractional_update_into_persistently _ (fun dq => s ↦*{dq} vs) dq

instance ownSliceCap_update_to_persistent (s : GoSlice) (dq : DFrac) :
    UpdateIntoPersistently (ownSliceCap (GF := GF) V s dq) (ownSliceCap V s DFrac.discard) :=
  dfractional_update_into_persistently _ (fun dq => ownSliceCap V s dq) dq

theorem ownSliceCap_wf (s : GoSlice) (dq : DFrac) :
    ownSliceCap (GF := GF) V s dq ⊢ ⌜0 ≤ sint.Z s.len ∧ sint.Z s.len ≤ sint.Z s.cap⌝ := by
  rw [ownSliceCap_unseal]; unfold ownSliceCapDef
  iintro (%H | ⟨%H, _⟩)
  · ipureintro; obtain ⟨_, h1, h2⟩ := H; rw [← h2]; omega
  · ipureintro; exact H

/-- Only for backwards compatibility; the non-primed version is more precise
about signed length. -/
theorem ownSliceCap_wf' (s : GoSlice) (dq : DFrac) :
    ownSliceCap (GF := GF) V s dq ⊢ ⌜uint.Z s.len ≤ uint.Z s.cap⌝ := by
  iintro H
  icases ownSliceCap_wf s dq $$ H with %H
  ipureintro; word

theorem ownSlice_wf (s : GoSlice) (dq : DFrac) (vs : List V) :
    (s ↦*{dq} vs : IProp GF) ⊢ ⌜0 ≤ sint.Z s.len ∧ sint.Z s.len ≤ sint.Z s.cap⌝ := by
  rw [ownSlice_unseal]; unfold ownSliceDef
  iintro (%H | ⟨H, %Hl⟩)
  · obtain ⟨rfl, _⟩ := H
    ipureintro; simp only [slice.nil]; decide
  · icases array_len _ _ _ _ $$ H with %Hlen
    ipureintro; constructor <;> omega

/-- Only for backwards compatibility; the non-primed version is more precise
about signed length. -/
theorem ownSlice_wf' (s : GoSlice) (dq : DFrac) (vs : List V) :
    (s ↦*{dq} vs : IProp GF) ⊢ ⌜uint.Z s.len ≤ uint.Z s.cap⌝ := by
  iintro H
  icases ownSlice_wf s dq vs $$ H with %H
  ipureintro; word

include preSem in
theorem ownSliceCap_nil : ⊢ ownSliceCap (GF := GF) V slice.nil (DFrac.own 1) := by
  rw [ownSliceCap_unseal]; unfold ownSliceCapDef
  ileft; ipureintro
  refine ⟨?_, by decide, rfl⟩
  simp only [sliceIndexRef, slice.nil]
  have : sint.Z (0 : w64) = 0 := rfl
  rw [this, go.arrayIndexRef_0]

include preSem in
/-- A variant of `slice_slice_trivial` that's easier to use with `icases` and
more discoverable with search. -/
theorem ownSlice_trivial_slice (s : GoSlice) (dq : DFrac) (vs : List V) :
    (s ↦*{dq} vs : IProp GF) ⊣⊢ slice.slice s V (W64 0) s.len ↦*{dq} vs := by
  rw [← slice_slice_trivial (V := V)]; exact .rfl

include preSem in
theorem ownSlice_trivial_slice_2 (s : GoSlice) (dq : DFrac) (vs : List V) :
    (slice.slice s V (W64 0) s.len ↦*{dq} vs : IProp GF) ⊢ s ↦*{dq} vs :=
  (ownSlice_trivial_slice s dq vs).2

theorem ownSlice_elem_acc (i : Int) (v : V) (s : GoSlice) (dq : DFrac) (vs : List V)
    (hpos : 0 ≤ i) (hlookup : vs[i.toNat]? = some v) :
    (s ↦*{dq} vs : IProp GF) ⊢
      typedPointsto (sliceIndexRef V i s) v dq ∗
      (∀ v', typedPointsto (sliceIndexRef V i s) v' dq -∗ s ↦*{dq} (vs.set i.toNat v')) := by
  rw [ownSlice_unseal]; unfold ownSliceDef
  iintro (%H | ⟨Hsl, %Hl⟩)
  · rw [H.2] at hlookup; simp at hlookup
  · icases array_acc (V := V) s.ptr i dq _ (array.mk (sint.Z s.len) vs) v hpos hlookup $$ Hsl
      with ⟨Hv, Hsl⟩
    simp only [sliceIndexRef]
    iframe Hv
    iintro %v' Hv'
    iright
    isplitl [Hsl Hv']
    · iapply Hsl $$ Hv'
    · ipureintro; exact Hl

/-- FIXME: maintain that owned array length doesn't overflow 64 bits? -/
theorem slice_array (l : Loc) (n : Int) (a : GoArray V n) (hlen : a.arr.length < 2 ^ 63) :
    (typedPointsto l a (DFrac.own 1) : IProp GF) ⊢
      slice.mk l (W64 n) (W64 n) ↦* a.arr := by
  obtain ⟨arr⟩ := a
  iintro H
  icases array_len _ _ _ _ $$ H with %Hn
  rw [ownSlice_unseal]; unfold ownSliceDef
  iright
  have : sint.Z (W64 n) = n := by subst Hn; word
  simp only
  rw [this]
  iframe H
  ipureintro; omega

end lemmas

/-! ## List lemmas -/

theorem list_set_lookup_self {A : Type} (l : List A) (n : Nat) (v : A) (h : l[n]? = some v) :
    l.set n v = l := by
  apply List.ext_getElem?; intro j
  rw [List.getElem?_set]
  split
  · subst_vars; simp_all; exact (List.getElem?_eq_some_iff.1 h).1
  · rfl

theorem list_copy_step {A : Type} (vs vs' : List A) (n : Nat) (y : A) (h1 : n < vs.length)
    (hy : vs'[n]? = some y) :
    (vs'.take n ++ vs.drop n).set n y = vs'.take (n + 1) ++ vs.drop (n + 1) := by
  have h2 : n < vs'.length := (List.getElem?_eq_some_iff.1 hy).1
  have h3 : (vs'.take n).length = n := by simp; omega
  rw [List.set_append_right _ _ (by omega), h3, Nat.sub_self, List.take_add_one, hy,
    List.drop_eq_getElem_cons h1]
  simp only [List.append_assoc, List.set_cons_zero, Option.toList_some, List.singleton_append]

/-! ## Splitting and combining slices -/

theorem slice_mk_eq_nil (p : Loc) (l c : w64) :
    slice.mk p l c = slice.nil ↔ p = null ∧ l = 0 ∧ c = 0 := by
  simp [slice.nil, slice.mk]

section lemmas2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [GoSemanticsFunctions] [preSem : go.PreSemantics]
variable {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V]

include preSem in
theorem ownSlice_split (k : w64) (s : GoSlice) (dq : DFrac) (vs : List V) (low high : w64)
    (hle : 0 ≤ sint.Z low ∧ sint.Z low ≤ sint.Z k ∧ sint.Z k ≤ sint.Z high) :
    (slice.slice s V low high ↦*{dq} vs : IProp GF) ⊣⊢
      slice.slice s V low k ↦*{dq} vs.take (sint.nat k - sint.nat low) ∗
      slice.slice s V k high ↦*{dq} vs.drop (sint.nat k - sint.nat low) := by
  obtain ⟨h0, h1, h2⟩ := hle
  have hkl : sint.Z (k - low) = sint.Z k - sint.Z low := by word
  have hhl : sint.Z (high - low) = sint.Z high - sint.Z low := by word
  have hhk : sint.Z (high - k) = sint.Z high - sint.Z k := by word
  have hn1 : sint.nat (k - low) = sint.nat k - sint.nat low := by word
  have hn2 : sint.Z (high - low) - sint.Z (k - low) = sint.Z (high - k) := by word
  have hp : arrayIndexRef V (sint.Z (k - low)) (arrayIndexRef V (sint.Z low) s.ptr) =
      arrayIndexRef V (sint.Z k) s.ptr := by
    rw [← go.arrayIndexRef_add]; congr 1; omega
  have e := array_split (GF := GF) (k - low) (arrayIndexRef V (sint.Z low) s.ptr) dq
    (sint.Z (high - low)) (array.mk _ vs) ⟨by omega, by omega⟩
  rw [hn1, hn2, hp] at e
  simp only [slice.slice, sliceIndexRef]
  rw [ownSlice_unseal]; unfold ownSliceDef
  constructor
  · iintro (%Hnil | ⟨H, %Hcap⟩)
    · obtain ⟨Hs, rfl⟩ := Hnil
      rw [slice_mk_eq_nil] at Hs
      obtain ⟨Hp, Hl, Hc⟩ := Hs
      have hk : k = low := by word
      have hh : high = low := by word
      subst hk; subst hh
      isplitl [] <;> (ileft; ipureintro; simp [slice_mk_eq_nil, Hp, Hc])
    · icases e.1 $$ H with ⟨H1, H2⟩
      isplitl [H1]
      · iright; iframe H1; ipureintro; dsimp only at Hcap ⊢; word
      · iright; iframe H2; ipureintro; dsimp only at Hcap ⊢; word
  · iintro ⟨(%Hnil1 | ⟨H1, %Hcap1⟩), (%Hnil2 | ⟨H2, %Hcap2⟩)⟩
    · ileft; ipureintro
      obtain ⟨Hs1, Hv1⟩ := Hnil1
      obtain ⟨Hs2, Hv2⟩ := Hnil2
      rw [slice_mk_eq_nil] at Hs1 Hs2
      refine ⟨?_, ?_⟩
      · rw [slice_mk_eq_nil]; exact ⟨Hs1.1, by word, Hs1.2.2⟩
      · rw [← List.take_append_drop (sint.nat k - sint.nat low) vs, Hv1, Hv2]; rfl
    · icases typedPointsto_not_null _ _ _ $$ H2 with %Hnn
      exfalso; apply Hnn
      obtain ⟨Hs1, _⟩ := Hnil1
      rw [slice_mk_eq_nil] at Hs1
      have hk : k = low := by word
      subst hk; exact Hs1.1
    · icases typedPointsto_not_null _ _ _ $$ H1 with %Hnn
      exfalso; apply Hnn
      obtain ⟨Hs2, _⟩ := Hnil2
      rw [slice_mk_eq_nil, ← hp] at Hs2
      exact go.arrayIndexRef_null_inv _ _ _ Hs2.1
    · iright
      isplitl [H1 H2]
      · iapply e.2; iframe H1 H2
      · ipureintro; dsimp only at *; word

include preSem in
theorem ownSlice_combine (k : w64) (s : GoSlice) (dq : DFrac) (vs1 vs2 : List V) (low high : w64)
    (hwf : vs1.length = sint.nat k - sint.nat low ∧
      0 ≤ sint.Z low ∧ sint.Z low ≤ sint.Z k ∧ sint.Z k ≤ sint.Z high) :
    (slice.slice s V low k ↦*{dq} vs1 : IProp GF) ⊢
      slice.slice s V k high ↦*{dq} vs2 -∗ slice.slice s V low high ↦*{dq} (vs1 ++ vs2) := by
  iintro H1 H2
  iapply (ownSlice_split k s dq (vs1 ++ vs2) low high hwf.2).2
  rw [← hwf.1, List.take_left, List.drop_left]
  iframe H1 H2

include preSem in
theorem ownSlice_split_all (k : w64) (s : GoSlice) (dq : DFrac) (vs : List V)
    (hk : 0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z s.len) :
    (s ↦*{dq} vs : IProp GF) ⊣⊢
      slice.slice s V (W64 0) k ↦*{dq} vs.take (sint.nat k) ∗
      slice.slice s V k s.len ↦*{dq} vs.drop (sint.nat k) := by
  refine (ownSlice_trivial_slice s dq vs).trans ?_
  refine (ownSlice_split k s dq vs (W64 0) s.len ⟨by decide, by word, hk.2⟩).trans ?_
  have : sint.nat k - sint.nat (W64 0) = sint.nat k := by word
  rw [this]; exact .rfl

include preSem in
private theorem own_slice_cap_same_end (s s' : GoSlice) (dq : DFrac)
    (hend : sliceIndexRef V (sint.Z s.len) s = sliceIndexRef V (sint.Z s'.len) s')
    (hcap : sint.Z s.cap - sint.Z s.len = sint.Z s'.cap - sint.Z s'.len)
    (hwf : 0 ≤ sint.Z s.len ∧ 0 ≤ sint.Z s'.len) :
    ownSliceCap (GF := GF) V s dq ⊣⊢ ownSliceCap V s' dq := by
  rw [ownSliceCap_unseal]; unfold ownSliceCapDef
  rw [hend, hcap]
  have e1 : s.len = s.cap ↔ s'.len = s'.cap := by
    constructor <;> intro h <;> word
  have e2 : (sint.Z s.len ≤ sint.Z s.cap) ↔ (sint.Z s'.len ≤ sint.Z s'.cap) := by omega
  simp only [e1, e2, hwf.1, hwf.2, true_and]
  exact .rfl

include preSem in
/-- `ownSliceCap` only depends on where the end of the slice is. -/
theorem ownSliceCap_slice_change_first (s : GoSlice) (low low' high : w64) (dq : DFrac)
    (hb : sint.Z high ≤ sint.Z s.cap ∧ 0 ≤ sint.Z low ∧ sint.Z low ≤ sint.Z high ∧
      0 ≤ sint.Z low' ∧ sint.Z low' ≤ sint.Z high) :
    ownSliceCap (GF := GF) V (slice.slice s V low high) dq ⊢
      ownSliceCap V (slice.slice s V low' high) dq := by
  refine (own_slice_cap_same_end _ _ dq ?_ ?_ ?_).1
  · simp only [slice.slice, sliceIndexRef]
    rw [← go.arrayIndexRef_add, ← go.arrayIndexRef_add]; congr 1; word
  · simp only [slice.slice]; word
  · simp only [slice.slice]; constructor <;> word

include preSem in
theorem ownSliceCap_slice (s : GoSlice) (low : w64) (dq : DFrac)
    (hb : 0 ≤ sint.Z low ∧ sint.Z low ≤ sint.Z s.len ∧ sint.Z s.len ≤ sint.Z s.cap) :
    ownSliceCap (GF := GF) V s dq ⊣⊢ ownSliceCap V (slice.slice s V low s.len) dq := by
  refine own_slice_cap_same_end _ _ dq ?_ ?_ ?_
  · simp only [slice.slice, sliceIndexRef]
    rw [← go.arrayIndexRef_add]; congr 1; word
  · simp only [slice.slice]; word
  · simp only [slice.slice]; constructor <;> word

include preSem in
/-- Divide ownership of `s ↦* vs` around a slice `slice.slice s V low high`.

This is not the only choice; see `ownSlice_slice_with_cap` for a variation
that uses capacity. -/
theorem ownSlice_slice (low high : w64) (s : GoSlice) (dq : DFrac) (vs : List V)
    (hb : 0 ≤ sint.Z low ∧ sint.Z low ≤ sint.Z high ∧ sint.Z high ≤ sint.Z s.len) :
    (s ↦*{dq} vs : IProp GF) ⊣⊢
      slice.slice s V (W64 0) low ↦*{dq} vs.take (sint.nat low) ∗
      slice.slice s V low high ↦*{dq} subslice (sint.nat low) (sint.nat high) vs ∗
      -- after the sliced part
      slice.slice s V high s.len ↦*{dq} vs.drop (sint.nat high) := by
  refine (ownSlice_trivial_slice s dq vs).trans ?_
  refine (ownSlice_split low s dq vs (W64 0) s.len ⟨by decide, by word, by omega⟩).trans ?_
  refine (sep_congr .rfl (ownSlice_split high s dq _ low s.len ⟨by omega, by omega, by omega⟩)).trans ?_
  have h0 : sint.nat low - sint.nat (W64 0) = sint.nat low := by word
  have h1 : (vs.drop (sint.nat low)).take (sint.nat high - sint.nat low) =
      subslice (sint.nat low) (sint.nat high) vs := by
    simp only [subslice, List.drop_take]
  have h2 : (vs.drop (sint.nat low)).drop (sint.nat high - sint.nat low) =
      vs.drop (sint.nat high) := by
    rw [List.drop_drop]; congr 1; word
  rw [h0, h1, h2]; exact .rfl


include preSem in
theorem ownSlice_slice_absorb_capacity (s : GoSlice) (vs : List V) (low high : w64)
    (hb : 0 ≤ sint.Z low ∧ sint.Z low ≤ sint.Z high ∧ sint.Z high ≤ sint.Z s.len) :
    (slice.slice s V high s.len ↦* vs ∗ ownSliceCap V s (DFrac.own 1) : IProp GF) ⊢
      ownSliceCap V (slice.slice s V low high) (DFrac.own 1) := by
  iintro ⟨Hvs, Hcap⟩
  ihave %Hlen := ownSlice_len _ _ _ $$ Hvs
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hvs
  ihave %Hwf' := ownSliceCap_wf _ _ $$ Hcap
  simp only [slice.slice] at Hlen Hwf
  iapply ownSliceCap_slice_change_first s (W64 0) low high _ ⟨by omega, by word, by word, hb.1, hb.2.1⟩
  have hs0 : slice.slice s V (W64 0) high = slice.mk s.ptr high s.cap := by
    simp only [slice.slice, sliceIndexRef]
    rw [show sint.Z (W64 0) = 0 from rfl, go.arrayIndexRef_0]
    congr 1 <;> simp
  rw [hs0]
  simp only [slice.slice, sliceIndexRef]
  rw [ownSliceCap_unseal, ownSlice_unseal]; unfold ownSliceCapDef ownSliceDef
  simp only [sliceIndexRef]
  have hrl : arrayIndexRef V (sint.Z (s.len - high)) (arrayIndexRef V (sint.Z high) s.ptr) =
      arrayIndexRef V (sint.Z s.len) s.ptr := by
    rw [← go.arrayIndexRef_add]; congr 1; word
  icases Hcap with (%Hcn | ⟨%_, %a, Ha⟩)
  · icases Hvs with (%Hvn | ⟨Hvs, %_⟩)
    · -- `Hvs` also nil: `high = s.len = s.cap`, and the result capacity is nil
      obtain ⟨Hvn, _⟩ := Hvn
      rw [slice_mk_eq_nil] at Hvn
      ileft; ipureintro
      exact ⟨Hvn.1, by omega, by word⟩
    · -- `Hvs` non-nil: use its points-to as the result capacity buffer
      iright
      isplit
      · ipureintro; constructor <;> omega
      have : sint.Z s.cap - sint.Z high = sint.Z (s.len - high) := by rw [← Hcn.2.2]; word
      rw [this]
      iexists _
      iexact Hvs
  · icases Hvs with (%Hvn | ⟨Hvs, %_⟩)
    · -- `Hvs` nil contradicts the non-nil capacity
      icases typedPointsto_not_null _ _ _ $$ Ha with %Hnn
      exfalso; apply Hnn
      obtain ⟨Hvn, _⟩ := Hvn
      rw [slice_mk_eq_nil] at Hvn
      rw [← hrl, Hvn.1, show s.len - high = 0 from Hvn.2.1]
      exact go.arrayIndexRef_0 _ _
    · obtain ⟨arr'⟩ := a
      ihave %Hlen' := array_len _ _ _ _ $$ Ha
      iright
      isplit
      · ipureintro; constructor <;> omega
      have e := array_split (GF := GF) (s.len - high) (arrayIndexRef V (sint.Z high) s.ptr)
        (DFrac.own 1) (sint.Z s.cap - sint.Z high) (array.mk _ (vs ++ arr')) ⟨by word, by word⟩
      have hl : vs.length = sint.nat (s.len - high) := Hlen.1
      rw [← hl, List.take_left, List.drop_left, hrl,
        show sint.Z s.cap - sint.Z high - sint.Z (s.len - high) = sint.Z s.cap - sint.Z s.len by
          word] at e
      iexists _
      iapply e.2
      iframe Hvs Ha

include preSem in
/-- Divide ownership of `s ↦* vs ∗ ownSliceCap V s` around a slice
`slice.slice s V low high`, moving ownership between `high` and `s.len` into
the capacity of the slice.

TODO: could generalize to `⊣⊢`; just need to generalize some deps. -/
theorem ownSlice_slice_with_cap (low high : w64) (s : GoSlice) (vs : List V)
    (hb : 0 ≤ sint.Z low ∧ sint.Z low ≤ sint.Z high ∧ sint.Z high ≤ sint.Z s.len) :
    (s ↦* vs ∗ ownSliceCap V s (DFrac.own 1) : IProp GF) ⊢
      slice.slice s V (W64 0) low ↦* vs.take (sint.nat low) ∗
      slice.slice s V low high ↦* subslice (sint.nat low) (sint.nat high) vs ∗
      -- after the sliced part + capacity of original slice
      ownSliceCap V (slice.slice s V low high) (DFrac.own 1) := by
  iintro ⟨Hs, Hcap⟩
  icases (ownSlice_slice low high s _ vs hb).1 $$ Hs with ⟨Hs1, Hs2, Hs3⟩
  iframe Hs1 Hs2
  iapply ownSlice_slice_absorb_capacity s _ low high hb
  iframe Hs3 Hcap

include preSem in
theorem ownSliceCap_split (high : w64) (s : GoSlice) :
    (ownSliceCap V s (DFrac.own 1) ∗
      ⌜sint.Z s.len ≤ sint.Z high ∧ sint.Z high ≤ sint.Z s.cap⌝ : IProp GF) ⊢
      ∃ vs' : List V, slice.slice s V s.len high ↦* vs' ∗
        ownSliceCap V (slice.slice s V s.len high) (DFrac.own 1) := by
  iintro ⟨Hcap, %Hb⟩
  simp only [slice.slice, sliceIndexRef]
  rw [ownSlice_unseal, ownSliceCap_unseal]; unfold ownSliceDef ownSliceCapDef
  simp only [sliceIndexRef]
  icases Hcap with (%Hcn | ⟨%Hwf, %a, Ha⟩)
  · obtain ⟨Hnull, _, Hlc⟩ := Hcn
    have hh : high = s.cap := by word
    subst hh
    iexists []
    rw [← Hlc, BitVec.sub_self]
    isplitl []
    · ileft; ipureintro; exact ⟨by rw [slice_mk_eq_nil]; exact ⟨Hnull, rfl, rfl⟩, rfl⟩
    · ileft; ipureintro
      refine ⟨?_, by decide, rfl⟩
      have h0 : sint.Z (0#64 : w64) = 0 := rfl
      rw [h0, go.arrayIndexRef_0]; exact Hnull
  · obtain ⟨arr⟩ := a
    ihave %Hlen := array_len _ _ _ _ $$ Ha
    have e := array_split (GF := GF) (high - s.len) (arrayIndexRef V (sint.Z s.len) s.ptr)
      (DFrac.own 1) (sint.Z s.cap - sint.Z s.len) (array.mk _ arr) ⟨by word, by word⟩
    rw [show sint.Z s.cap - sint.Z s.len - sint.Z (high - s.len) =
        sint.Z (s.cap - s.len) - sint.Z (high - s.len) by word,
      ← go.arrayIndexRef_add] at e
    dsimp only at e
    icases e.1 $$ Ha with ⟨H1, H2⟩
    iexists (arr.take (sint.nat (high - s.len)))
    isplitl [H1]
    · iright; iframe H1; ipureintro; word
    · iright
      isplit
      · ipureintro; constructor <;> word
      iexists _
      rw [← go.arrayIndexRef_add]
      iexact H2

include preSem in
/-- An unusual use case for slicing where in `s[low:high]` we have
`len(s) ≤ high`. This moves elements from the hidden capacity of `s` into its
actual contents. -/
theorem ownSlice_slice_into_capacity (low high : w64) (s : GoSlice) (vs : List V) :
    (s ↦* vs ∗ ownSliceCap V s (DFrac.own 1) ∗
      ⌜0 ≤ sint.Z low ∧ sint.Z low ≤ sint.Z high ∧
        sint.Z s.len ≤ sint.Z high ∧ sint.Z high ≤ sint.Z s.cap⌝ : IProp GF) ⊢
      ∃ vs_cap : List V,
        slice.slice s V (W64 0) low ↦* (vs ++ vs_cap).take (sint.nat low) ∗
        slice.slice s V low high ↦* (vs ++ vs_cap).drop (sint.nat low) ∗
        ownSliceCap V (slice.slice s V low high) (DFrac.own 1) := by
  iintro ⟨Hs, Hcap, %Hb⟩
  icases ownSliceCap_split high s $$ [Hcap] with ⟨%vs', Hs', Hcap⟩
  · iframe Hcap; ipureintro; exact ⟨Hb.2.2.1, Hb.2.2.2⟩
  ihave %Hlen := ownSlice_len _ _ _ $$ Hs
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hs
  ihave %Hlen' := ownSlice_len _ _ _ $$ Hs'
  ihave Hcap := ownSliceCap_slice_change_first s s.len low high _
    ⟨Hb.2.2.2, Hwf.1, Hb.2.2.1, Hb.1, Hb.2.1⟩ $$ Hcap
  iframe Hcap
  iexists vs'
  simp only [slice.slice] at Hlen'
  by_cases hl : sint.Z low ≤ sint.Z s.len
  · icases (ownSlice_split_all low s _ vs ⟨Hb.1, hl⟩).1 $$ Hs with ⟨Hs1, Hs2⟩
    rw [List.take_append_of_le_length (by word), List.drop_append_of_le_length (by word)]
    iframe Hs1
    iapply ownSlice_combine s.len s _ (vs.drop (sint.nat low)) vs' low high
      ⟨by simp only [List.length_drop]; word, Hb.1, hl, Hb.2.2.1⟩ $$ Hs2 Hs'
  · icases (ownSlice_split low s _ vs' s.len high ⟨Hwf.1, by omega, Hb.2.1⟩).1 $$ Hs'
      with ⟨Hs1, Hs2⟩
    rw [List.take_append, List.drop_append,
      List.take_of_length_le (l := vs) (i := sint.nat low) (by word),
      List.drop_of_length_le (l := vs) (i := sint.nat low) (by word), List.nil_append,
      show sint.nat low - vs.length = sint.nat low - sint.nat s.len by word]
    iframe Hs2
    iapply ownSlice_combine s.len s _ vs _ (W64 0) low
      ⟨by word, by decide, Hwf.1, by omega⟩ $$ [Hs] Hs1
    iapply (ownSlice_trivial_slice s _ vs).1 $$ Hs

include preSem in
/-- Undoing an in-place `append` onto `sl` (to `slice.slice sl V 0 N`): the first
`len(sl)` elements are `sl`'s again, and the rest goes back into `sl`'s capacity. -/
theorem ownSlice_append_undo_in_place (sl : GoSlice) (vs vs' : List V) (N : w64)
    (hb : 0 ≤ sint.Z sl.len ∧ sint.Z sl.len ≤ sint.Z N ∧ sint.Z N ≤ sint.Z sl.cap)
    (hl : vs.length = sint.nat sl.len) :
    (slice.slice sl V (W64 0) N ↦* (vs ++ vs') ∗
      ownSliceCap V (slice.slice sl V (W64 0) N) (DFrac.own 1) : IProp GF) ⊢
      sl ↦* vs ∗ ownSliceCap V sl (DFrac.own 1) := by
  obtain ⟨h0, h1, h2⟩ := hb
  iintro ⟨Hs, Hcap⟩
  icases (ownSlice_split sl.len sl _ (vs ++ vs') (W64 0) N ⟨by decide, h0, h1⟩).1 $$ Hs
    with ⟨H1, H2⟩
  have hk : sint.nat sl.len - sint.nat (W64 0) = vs.length := by rw [hl]; rfl
  rw [hk, List.take_left, List.drop_left]
  isplitl [H1]
  · iapply ownSlice_trivial_slice_2 $$ H1
  ihave Hcap := ownSliceCap_slice_change_first sl (W64 0) sl.len N _
    ⟨h2, by decide, by word, h0, h1⟩ $$ Hcap
  have ht : 0 ≤ sint.Z (slice.slice sl V sl.len N).len := by
    simp only [slice.slice]; word
  ihave Hc := ownSlice_slice_absorb_capacity (slice.slice sl V sl.len N) vs' (W64 0) (W64 0)
    ⟨by decide, by decide, ht⟩ $$ [H2 Hcap]
  · iframe Hcap; iapply (ownSlice_trivial_slice _ _ _).1 $$ H2
  rw [slice_slice sl sl.len N (W64 0) (W64 0) ⟨by word, by word⟩,
    show sl.len + W64 0 = sl.len by word]
  iapply (ownSliceCap_slice sl sl.len _ ⟨h0, Int.le_refl _, by omega⟩).2 $$ Hc

end lemmas2

/-! ## What an append keeps of its input slice -/

section slice_keep
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [GoSemanticsFunctions] [preSem : go.PreSemantics]
variable {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V]

/-- **What an append chain keeps of its input slice**: the slice `b'` that a chain of `append`s
returned from `b` is `b[0:N]` (the same array, from `b`'s start, with `b`'s capacity: every
append was in place), or `b`'s array (with some contents) and capacity are owned again and the
result does not fit `b`'s capacity (some append reallocated, which Go's `append` does only when the
result does not fit: `sliceKeep_fit`; Go's `append` never writes to the array it copies from, and
no later append of the chain writes to `b`'s array once it is left). For a caller that keeps a
reusable buffer across an append chain. `wp_slice_append_keep` gives it for one `append`,
`sliceKeep_trans` chains it. -/
noncomputable def sliceKeep (V : Type) [ZeroVal V] [TypedPointsto (GF := GF) V] (b b' : GoSlice) : IProp GF :=
  iprop(⌜∃ N : w64, b' = slice.slice b V (W64 0) N ∧ sint.Z b.len ≤ sint.Z N ∧
      sint.Z N ≤ sint.Z b.cap⌝ ∨
    ⌜sint.Z b.len ≤ sint.Z b.cap ∧ sint.Z b.cap < sint.Z b'.len⌝ ∗
      ∃ ys : List V, b ↦* ys ∗ ownSliceCap V b (DFrac.own 1))

theorem sliceKeep_refl (b : GoSlice) (h : 0 ≤ sint.Z b.len ∧ sint.Z b.len ≤ sint.Z b.cap) :
    ⊢ sliceKeep (GF := GF) V b b := by
  unfold sliceKeep
  ileft
  ipureintro
  exact ⟨b.len, slice_slice_trivial b, Int.le_refl _, h.2⟩

include preSem in
/-- Two steps of a chain: `b1` from `b`, `b2` from `b1`. -/
theorem sliceKeep_trans (b b1 b2 : GoSlice) (hb : 0 ≤ sint.Z b.len) :
    sliceKeep (GF := GF) V b b1 ∗ sliceKeep V b1 b2 ⊢ sliceKeep V b b2 := by
  unfold sliceKeep
  iintro ⟨(%H1 | H1), H2⟩
  · obtain ⟨N1, rfl, h1, h1'⟩ := H1
    icases H2 with (%H2 | ⟨%Hg2, %ys, Hs, Hcap⟩)
    · obtain ⟨N2, rfl, h2, h2'⟩ := H2
      ileft
      ipureintro
      simp only [slice.slice] at h2 h2'
      refine ⟨N2, ?_, by word, by word⟩
      rw [slice_slice b (W64 0) N1 (W64 0) N2 ⟨by decide, by decide⟩]
      congr 1; word
    · iright
      isplitr
      · ipureintro
        simp only [slice.slice] at Hg2
        constructor <;> word
      ihave %Hlen := ownSlice_len _ _ _ $$ Hs
      have hl : (ys.take (sint.nat b.len)).length = sint.nat b.len := by
        rw [List.length_take]; simp only [slice.slice] at Hlen
        have : sint.nat b.len ≤ ys.length := by rw [Hlen.1]; word
        omega
      iexists ys.take (sint.nat b.len)
      iapply ownSlice_append_undo_in_place b (ys.take (sint.nat b.len)) (ys.drop (sint.nat b.len)) N1
        ⟨hb, h1, h1'⟩ hl
      rw [List.take_append_drop]
      iframe
  · icases H1 with ⟨%Hg1, H1⟩
    iright
    icases H2 with (%H2 | ⟨%Hg2, -⟩)
    · obtain ⟨N2, rfl, h2, h2'⟩ := H2
      isplitr
      · ipureintro
        simp only [slice.slice]
        constructor <;> word
      iexact H1
    · isplitr
      · ipureintro
        constructor <;> omega
      iexact H1

include preSem in
/-- The in-place case's pure content: the same array and capacity. -/
theorem sliceKeep_ptr (b b' : GoSlice) :
    sliceKeep (GF := GF) V b b' ⊢
      ⌜b'.ptr = b.ptr ∧ b'.cap = b.cap⌝ ∨ ∃ ys : List V, b ↦* ys ∗ ownSliceCap V b (DFrac.own 1) := by
  unfold sliceKeep
  iintro (%H | H)
  · obtain ⟨N, rfl, -, -⟩ := H
    ileft
    ipureintro
    simp only [slice.slice, sliceIndexRef]
    refine ⟨?_, by word⟩
    have : sint.Z (W64 0) = 0 := rfl
    rw [this, go.arrayIndexRef_0]
  · iright
    icases H with ⟨-, H⟩
    iexact H

include preSem in
/-- **An append chain whose result fits `b`'s capacity was in place**: the same array and
capacity (the grow case has `cap b < len b'`). -/
theorem sliceKeep_fit (b b' : GoSlice) (h : sint.Z b'.len ≤ sint.Z b.cap) :
    sliceKeep (GF := GF) V b b' ⊢ ⌜b'.ptr = b.ptr ∧ b'.cap = b.cap⌝ := by
  unfold sliceKeep
  iintro (%H | ⟨%H, -⟩)
  · obtain ⟨N, rfl, -, -⟩ := H
    ipureintro
    simp only [slice.slice, sliceIndexRef]
    refine ⟨?_, by word⟩
    have : sint.Z (W64 0) = 0 := rfl
    rw [this, go.arrayIndexRef_0]
  · exfalso; omega

end slice_keep

/-! ## A capacity of zero values

`make` and a reallocating `append` zero their new array, so the capacity they give holds
zero values: `ownSliceCapZero`. Growing a slice keeps the old spare capacity's elements and
zeroes only the new ones: `ownSliceCapZeroFrom`, zero from the old capacity on. Both imply
`ownSliceCap` (`ownSliceCapZero_ownSliceCap`, `ownSliceCapZeroFrom_ownSliceCap`): `iframe` uses
both on its own, and `iexact`, `iapply` and specialization use the first, and
`ownSlice_extend_zero` reslices a slice up into its zero capacity (`s[:high]`,
`reflect.Value.SetLen`), its new elements zero. -/

noncomputable section capZero
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [GoSemanticsFunctions] [preSem : go.PreSemantics]

/-- The capacity of `s` holding zero values: the elements past its length, up to its
capacity, are `zero_val V`. -/
def ownSliceCapZeroDef (V : Type) [ZeroVal V] [TypedPointsto (GF := GF) V]
    (s : GoSlice) (dq : DFrac) : IProp GF :=
  iprop(⌜0 ≤ sint.Z s.len ∧ sint.Z s.len ≤ sint.Z s.cap⌝ ∗
    slice.slice s V s.len s.cap ↦*{dq} List.replicate (sint.nat (s.cap - s.len)) (zero_val V))

@[irreducible] def ownSliceCapZero (V : Type) [ZeroVal V] [TypedPointsto (GF := GF) V]
    (s : GoSlice) (dq : DFrac) : IProp GF :=
  ownSliceCapZeroDef V s dq

theorem ownSliceCapZero_unseal : @ownSliceCapZero = @ownSliceCapZeroDef := by
  funext; with_unfolding_all rfl

/-- The capacity of `s` holding zero values from index `k` on (`len(s) ≤ k ≤ cap(s)`): the
elements from `len(s)` to `k` are arbitrary, those from `k` to `cap(s)` are `zero_val V`. -/
def ownSliceCapZeroFromDef (V : Type) [ZeroVal V] [TypedPointsto (GF := GF) V]
    (s : GoSlice) (k : w64) (dq : DFrac) : IProp GF :=
  iprop(⌜0 ≤ sint.Z s.len ∧ sint.Z s.len ≤ sint.Z k ∧ sint.Z k ≤ sint.Z s.cap⌝ ∗
    (∃ ys : List V, slice.slice s V s.len k ↦*{dq} ys) ∗
    ownSliceCapZero V (slice.slice s V (W64 0) k) dq)

@[irreducible] def ownSliceCapZeroFrom (V : Type) [ZeroVal V] [TypedPointsto (GF := GF) V]
    (s : GoSlice) (k : w64) (dq : DFrac) : IProp GF :=
  ownSliceCapZeroFromDef V s k dq

theorem ownSliceCapZeroFrom_unseal : @ownSliceCapZeroFrom = @ownSliceCapZeroFromDef := by
  funext; with_unfolding_all rfl

variable {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V]

theorem ownSliceCapZero_wf (s : GoSlice) (dq : DFrac) :
    ownSliceCapZero (GF := GF) V s dq ⊢ ⌜0 ≤ sint.Z s.len ∧ sint.Z s.len ≤ sint.Z s.cap⌝ := by
  rw [ownSliceCapZero_unseal]; unfold ownSliceCapZeroDef
  iintro ⟨%H, _⟩
  ipureintro; exact H

include preSem in
/-- A slice whose length is its capacity has a (vacuous) zero capacity. -/
theorem ownSliceCapZero_empty (s : GoSlice) (dq : DFrac) (hcap : s.len = s.cap)
    (hlen : 0 ≤ sint.Z s.len) :
    ⊢ ownSliceCapZero (GF := GF) V s dq := by
  rw [ownSliceCapZero_unseal]; unfold ownSliceCapZeroDef
  rw [← hcap, BitVec.sub_self, show sint.nat (0#64 : w64) = 0 from rfl, List.replicate_zero]
  isplitl []
  · ipureintro; omega
  by_cases hn : sliceIndexRef V (sint.Z s.len) s = null
  · have : slice.slice s V s.len s.len = slice.nil := by
      simp only [slice.slice, slice_mk_eq_nil]
      refine ⟨hn, ?_, ?_⟩ <;> word
    rw [this]
    iapply ownSlice_nil
  · iapply ownSlice_empty dq (slice.slice s V s.len s.len) (by simp only [slice.slice]; word)
      (by simp only [slice.slice]; word)
    simp only [slice.slice]
    iapply array_empty _ _ hn

include preSem in
theorem ownSliceCapZero_ownSliceCap (s : GoSlice) :
    ownSliceCapZero (GF := GF) V s (DFrac.own 1) ⊢ ownSliceCap V s (DFrac.own 1) := by
  rw [ownSliceCapZero_unseal]; unfold ownSliceCapZeroDef
  iintro ⟨%Hb, Hz⟩
  have hS := slice_prefix_len (V := V) s s.cap
  have e := ownSlice_slice_absorb_capacity (GF := GF) (slice.slice s V (W64 0) s.cap)
    (List.replicate (sint.nat (s.cap - s.len)) (zero_val V)) (W64 0) s.len
    ⟨by word, by word, by rw [hS.1]; exact Hb.2⟩
  rw [hS.1, slice_slice_zero s s.cap s.len s.cap Hb.1,
    slice_slice_zero s s.cap (W64 0) s.len (by word), ← slice_slice_trivial (V := V) s] at e
  iapply e
  iframe Hz
  iapply ownSliceCap_empty (slice.slice s V (W64 0) s.cap) (by rw [hS.1, hS.2])
    (by rw [hS.1]; omega)

include preSem in
/-- Reslicing `s` up to `high` within its capacity (`s[:high]`, `reflect.Value.SetLen`): the
new elements are the zero capacity's. -/
theorem ownSlice_extend_zero (high : w64) (s : GoSlice) (dq : DFrac) (vs : List V)
    (hb : sint.Z s.len ≤ sint.Z high ∧ sint.Z high ≤ sint.Z s.cap) :
    (s ↦*{dq} vs ∗ ownSliceCapZero V s dq : IProp GF) ⊢
      slice.slice s V (W64 0) high ↦*{dq}
        (vs ++ List.replicate (sint.nat (high - s.len)) (zero_val V)) ∗
      ownSliceCapZero V (slice.slice s V (W64 0) high) dq := by
  rw [ownSliceCapZero_unseal]; unfold ownSliceCapZeroDef
  iintro ⟨Hs, %Hwf, Hz⟩
  ihave %Hlen := ownSlice_len _ _ _ $$ Hs
  have es := ownSlice_split (GF := GF) high s dq
    (List.replicate (sint.nat (s.cap - s.len)) (zero_val V)) s.len s.cap ⟨Hwf.1, hb.1, hb.2⟩
  rw [List.take_replicate, List.drop_replicate,
    show min (sint.nat high - sint.nat s.len) (sint.nat (s.cap - s.len)) =
      sint.nat (high - s.len) by word,
    show sint.nat (s.cap - s.len) - (sint.nat high - sint.nat s.len) =
      sint.nat (s.cap - high) by word] at es
  icases es.1 $$ Hz with ⟨Hz1, Hz2⟩
  isplitl [Hs Hz1]
  · iapply ownSlice_combine s.len s dq vs _ (W64 0) high
      ⟨by rw [Hlen.1]; word, by word, by word, hb.1⟩ $$ [Hs] Hz1
    iapply (ownSlice_trivial_slice s dq vs).1 $$ Hs
  have hS := slice_prefix_len (V := V) s high
  rw [hS.1, hS.2, slice_slice_zero s high high s.cap (by omega)]
  isplitl []
  · ipureintro; omega
  iexact Hz2

include preSem in
/-- Zero elements just below a zero capacity join it: `s[:k]`'s capacity is zero when the
elements from `k` to `len(s)` are. -/
theorem ownSliceCapZero_absorb (k : w64) (s : GoSlice) (dq : DFrac)
    (hk : 0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z s.len) :
    (slice.slice s V k s.len ↦*{dq} List.replicate (sint.nat (s.len - k)) (zero_val V) ∗
      ownSliceCapZero V s dq : IProp GF) ⊢
      ownSliceCapZero V (slice.slice s V (W64 0) k) dq := by
  rw [ownSliceCapZero_unseal]; unfold ownSliceCapZeroDef
  iintro ⟨Hz1, %Hwf, Hz2⟩
  have hS := slice_prefix_len (V := V) s k
  rw [hS.1, hS.2, slice_slice_zero s k k s.cap hk.1,
    show sint.nat (s.cap - k) = sint.nat (s.len - k) + sint.nat (s.cap - s.len) by word,
    ← List.replicate_append_replicate]
  isplitl []
  · ipureintro; omega
  iapply ownSlice_combine s.len s dq _ _ k s.cap
    ⟨by rw [List.length_replicate]; word, hk.1, hk.2, Hwf.2⟩ $$ Hz1 Hz2

include preSem in
theorem ownSliceCapZeroFrom_ownSliceCap (s : GoSlice) (k : w64) :
    ownSliceCapZeroFrom (GF := GF) V s k (DFrac.own 1) ⊢ ownSliceCap V s (DFrac.own 1) := by
  rw [ownSliceCapZeroFrom_unseal]; unfold ownSliceCapZeroFromDef
  iintro ⟨%Hb, ⟨%ys, Hys⟩, Hz⟩
  ihave Hc := ownSliceCapZero_ownSliceCap _ $$ Hz
  have hS := slice_prefix_len (V := V) s k
  have e := ownSlice_slice_absorb_capacity (GF := GF) (slice.slice s V (W64 0) k) ys
    (W64 0) s.len ⟨by word, by word, by rw [hS.1]; exact Hb.2.1⟩
  rw [hS.1, slice_slice_zero s k s.len k Hb.1,
    slice_slice_zero s k (W64 0) s.len (by word), ← slice_slice_trivial (V := V) s] at e
  iapply e
  iframe Hys Hc

include preSem in
/-- Any capacity is zero from its end on. -/
theorem ownSliceCap_ownSliceCapZeroFrom (s : GoSlice) :
    ownSliceCap (GF := GF) V s (DFrac.own 1) ⊢ ownSliceCapZeroFrom V s s.cap (DFrac.own 1) := by
  iintro Hcap
  ihave %Hwf := ownSliceCap_wf _ _ $$ Hcap
  icases ownSliceCap_split s.cap s $$ [Hcap] with ⟨%ys, Hys, _⟩
  · iframe Hcap; ipureintro; omega
  rw [ownSliceCapZeroFrom_unseal]; unfold ownSliceCapZeroFromDef
  have hS := slice_prefix_len (V := V) s s.cap
  isplitl []
  · ipureintro; omega
  isplitl [Hys]
  · iexists ys; iexact Hys
  iapply ownSliceCapZero_empty (slice.slice s V (W64 0) s.cap) _ (by rw [hS.1, hS.2])
    (by rw [hS.1]; omega)

include preSem in
/-- A slice with a capacity zero from `k` on, resliced up to `k` (`s[:k]`): the elements from
`len(s)` to `k` are the old ones, past `k` the capacity is zero (`ownSlice_extend_zero` goes on
from there). -/
theorem ownSliceCapZeroFrom_extend (s : GoSlice) (k : w64) (dq : DFrac) (vs : List V) :
    (s ↦*{dq} vs ∗ ownSliceCapZeroFrom V s k dq : IProp GF) ⊢
      ∃ ys : List V, ⌜ys.length = sint.nat k - sint.nat s.len⌝ ∗
        slice.slice s V (W64 0) k ↦*{dq} (vs ++ ys) ∗
        ownSliceCapZero V (slice.slice s V (W64 0) k) dq := by
  rw [ownSliceCapZeroFrom_unseal]; unfold ownSliceCapZeroFromDef
  iintro ⟨Hs, %Hb, ⟨%ys, Hys⟩, Hz⟩
  ihave %Hlen := ownSlice_len _ _ _ $$ Hs
  ihave %Hylen := ownSlice_len _ _ _ $$ Hys
  iexists ys
  isplitl []
  · ipureintro; rw [Hylen.1]; simp only [slice.slice]; word
  iframe Hz
  iapply ownSlice_combine s.len s dq vs ys (W64 0) k
    ⟨by rw [Hlen.1]; word, by word, Hb.1, Hb.2.1⟩ $$ [Hs] Hys
  iapply (ownSlice_trivial_slice s dq vs).1 $$ Hs

instance ownSliceCapZero_from_assumption (p : Bool) (s : GoSlice) :
    FromAssumption p .in (ownSliceCapZero (GF := GF) V s (DFrac.own 1))
      (ownSliceCap V s (DFrac.own 1)) where
  from_assumption := intuitionisticallyIf_elim.trans (ownSliceCapZero_ownSliceCap s)

instance ownSliceCapZero_frame (p : Bool) (s : GoSlice) :
    Frame p (ownSliceCapZero (GF := GF) V s (DFrac.own 1)) (ownSliceCap V s (DFrac.own 1))
      iprop(emp) where
  frame := sep_emp.1.trans (intuitionisticallyIf_elim.trans (ownSliceCapZero_ownSliceCap s))

instance ownSliceCapZeroFrom_frame (p : Bool) (s : GoSlice) (k : w64) :
    Frame p (ownSliceCapZeroFrom (GF := GF) V s k (DFrac.own 1)) (ownSliceCap V s (DFrac.own 1))
      iprop(emp) where
  frame := sep_emp.1.trans
    (intuitionisticallyIf_elim.trans (ownSliceCapZeroFrom_ownSliceCap s k))

end capZero

/-! ## Instances with the `ZeroVal V` instance determined by `TypeRepr`

(see `go_zero_val_step'`) -/

instance (priority := high) index_ref_slice' [GooseExts] [GoLocalContext] [GoGlobalContext]
    [GoSemanticsFunctions] [go.PreSemantics] (elem_type : go.GoType) (i : w64) (s : GoSlice)
    {V : Type} {zv : ZeroVal V} [TypeRepr elem_type V] :
    ⟦IndexRef (go.SliceType elem_type), (#s, #i)⟧ ⤳[under]
    (if 0 ≤ sint.Z i ∧ sint.Z i < sint.Z s.len then
       #(sliceIndexRef V (sint.Z i) s)
     else Panic "slice index out of bounds") :=
  go.index_ref_slice elem_type i s

instance (priority := high) slice_slice_step_pure' [GooseExts] [GoLocalContext] [GoGlobalContext]
    [GoSemanticsFunctions] [go.PreSemantics] (elem_type : go.GoType) (s : GoSlice) (low high : w64)
    {V : Type} {zv : ZeroVal V} [TypeRepr elem_type V] :
    ⟦Slice (go.SliceType elem_type), (#s, #low, #high)⟧ ⤳[under]
    (if 0 ≤ sint.Z low ∧ sint.Z low ≤ sint.Z high ∧ sint.Z high ≤ sint.Z s.cap then
       #(slice.slice s V low high)
     else Panic "slice bounds out of range") :=
  go.slice_slice_step_pure elem_type s low high

instance (priority := high) fullSlice_slice_step_pure' [GooseExts] [GoLocalContext]
    [GoGlobalContext] [GoSemanticsFunctions] [go.PreSemantics] (elem_type : go.GoType) (s : GoSlice)
    (low high max : w64) {V : Type} {zv : ZeroVal V} [TypeRepr elem_type V] :
    ⟦FullSlice (go.SliceType elem_type), (#s, #low, #high, #max)⟧ ⤳[under]
    (if 0 ≤ sint.Z low ∧ sint.Z low ≤ sint.Z high ∧ sint.Z high ≤ sint.Z max ∧
        sint.Z max ≤ sint.Z s.cap then
       #(slice.fullSlice s V low high max)
     else Panic "slice bounds out of range") :=
  go.fullSlice_slice_step_pure elem_type s low high max

/-! ## WPs -/

section pure_wps
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [G : GooseGlobalGS hlc GF] [L : GooseLocalGS GF]
variable [GoSemanticsFunctions] [go.PreSemantics]

instance pure_wp_slice_len {st t : go.GoType} [st ↓u go.SliceType t] (sl : GoSlice) :
    PureWp (G := G) (L := L) True (App (Val #(functions go.len [st])) (Val #sl)) (Val #sl.len) :=
  pure_wp_val True (App (Val #(functions go.len [st])) (Val #sl)) #sl.len fun s E Φ _ => by
    rw [func_unfold]
    iintro HΦ
    wp_auto_lc 1
    iapply HΦ $$ Hlc1

instance pure_wp_slice_cap {st t : go.GoType} [st ↓u go.SliceType t] (sl : GoSlice) :
    PureWp (G := G) (L := L) True (App (Val #(functions go.cap [st])) (Val #sl)) (Val #sl.cap) :=
  pure_wp_val True (App (Val #(functions go.cap [st])) (Val #sl)) #sl.cap fun s E Φ _ => by
    rw [func_unfold]
    iintro HΦ
    wp_auto_lc 1
    iapply HΦ $$ Hlc1

instance pure_wp_slice_for_range (sl : GoSlice) (body : val) (t : go.GoType) :
    PureWp (G := G) (L := L) (body.isPanic = false)
      (App (App (Val (slice.forRange t)) (Val #sl)) (Val body))
      gl(let: "i" := GoAlloc go.int #(W64 0) in
        for: (λ: <>, (![go.int] "i") <⟨go.int⟩ (FuncResolve go.len [go.SliceType t]) #() #sl) ;
             (λ: <>, "i" <-[go.int] (![go.int] "i") +⟨go.int⟩ #(W64 1)) :=
          (λ: <>, body (![go.int] "i")
            (![t] (IndexRef (go.SliceType t) (#sl, (![go.int] "i")))))) where
  pure_wp_wp s E Φ K hb := by
    unfold slice.forRange
    iintro H
    wp_call_lc Hlc
    iapply H $$ Hlc

end pure_wps

section wps
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [GoSemanticsFunctions] [preSem : go.PreSemantics]
variable {s : Stuckness} {E : CoPset}
variable {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V]

/-- `make([]T, len, cap)`, which is never the nil slice: at capacity `0` its pointer is
`GoPrealloc`'s, which is not null (as Go's `make([]T, 0, 0)` is not `nil`), and otherwise its
capacity is not `0`. -/
theorem wp_slice_make3_nn {st t : go.GoType} [st ↓u go.SliceType t] [IntoValTyped (GF := GF) V t]
    (len cap : w64) (hle : 0 ≤ sint.Z len ∧ sint.Z len ≤ sint.Z cap) :
    {{ (True : IProp GF) }}
      (App (App (Val #(functions go.make3 [st])) (Val #len)) (Val #cap)) @ s; E
    {{ (sl : GoSlice), RET #sl;
        sl ↦* (List.replicate (sint.nat len) (zero_val V)) ∗
        ownSliceCapZero V sl (DFrac.own 1) ∗ ⌜sl.cap = cap ∧ sl ≠ slice.nil⌝ }} := by
  wp_start
  wp_if_destruct
  · exfalso; omega
  wp_if_destruct
  · exfalso; word
  wp_if_destruct
  · -- cap = 0 case: an arbitrary non-null address with no cells
    wp_apply wp_GoPrealloc as %p %hnn
    have hlen : len = W64 0 := by word
    subst hlen
    iapply HΦ
    isplitl []
    · have : sint.nat (W64 0) = 0 := rfl
      rw [this, List.replicate_zero]
      iapply ownSlice_empty _ _ (by rfl) (by word)
      iapply array_empty _ _ hnn
    isplitl []
    · iapply ownSliceCapZero_empty _ _ rfl (by word)
    · ipureintro
      exact ⟨rfl, fun h => hnn ((slice_mk_eq_nil _ _ _).1 h).1⟩
  · iapply HΦ
    have hz : (zero_val (GoArray V (sint.Z cap))).arr =
        List.replicate (sint.Z cap).toNat (zero_val V) := rfl
    have e := array_split (GF := GF) len p_ptr (DFrac.own 1) _ (zero_val (GoArray V (sint.Z cap)))
      ⟨by omega, by omega⟩
    rw [hz, List.take_replicate, List.drop_replicate,
      show min (sint.nat len) (sint.Z cap).toNat = sint.nat len by word,
      show (sint.Z cap).toNat - sint.nat len = sint.nat (cap - len) by word,
      show sint.Z cap - sint.Z len = sint.Z (cap - len) by word] at e
    icases e.1 $$ p with ⟨Hsl, Hcap⟩
    rw [ownSliceCapZero_unseal]; unfold ownSliceCapZeroDef
    simp only [slice.slice, sliceIndexRef]
    rw [ownSlice_unseal]; unfold ownSliceDef
    isplitl [Hsl]
    · iright; iframe Hsl; ipureintro; try dsimp only
      omega
    isplitl [Hcap]
    · isplitl []
      · ipureintro; try dsimp only
        omega
      iright
      isplitl [Hcap]
      · iexact Hcap
      · ipureintro; exact Int.le_refl _
    · ipureintro
      refine ⟨by first | rfl | trivial, fun h => Hif ?_⟩
      exact congrArg (fun s : GoSlice => s.cap) h

theorem wp_slice_make3 {st t : go.GoType} [st ↓u go.SliceType t] [IntoValTyped (GF := GF) V t]
    (len cap : w64) (hle : 0 ≤ sint.Z len ∧ sint.Z len ≤ sint.Z cap) :
    {{ (True : IProp GF) }}
      (App (App (Val #(functions go.make3 [st])) (Val #len)) (Val #cap)) @ s; E
    {{ (sl : GoSlice), RET #sl;
        sl ↦* (List.replicate (sint.nat len) (zero_val V)) ∗
        ownSliceCapZero V sl (DFrac.own 1) ∗ ⌜sl.cap = cap⌝ }} := by
  iintro %Φ _ HΦ
  wp_apply wp_slice_make3_nn len cap hle as %sl ⟨Hsl, Hcap, %H⟩
  iapply HΦ
  iframe
  ipureintro; exact H.1

/-- `make([]T, len)`, which is never the nil slice (`wp_slice_make3_nn`). -/
theorem wp_slice_make2_nn {st t : go.GoType} [st ↓u go.SliceType t] [IntoValTyped (GF := GF) V t]
    (len : w64) :
    {{ (⌜0 ≤ sint.Z len⌝ : IProp GF) }}
      (App (Val #(functions go.make2 [st])) (Val #len)) @ s; E
    {{ (sl : GoSlice), RET #sl;
        sl ↦* (List.replicate (sint.nat len) (zero_val V)) ∗ ownSliceCap V sl (DFrac.own 1) ∗
        ⌜sl ≠ slice.nil⌝ }} := by
  wp_start as %Hlen
  wp_apply wp_slice_make3_nn len len ⟨Hlen, Int.le_refl _⟩ as %sl ⟨Hsl, Hcap, %H⟩
  iapply HΦ
  iframe
  ipureintro; exact H.2

/-- `make([]T, len)`: `make([]T, len, len)`. Its capacity is its length, so the capacity
holds no elements (`wp_slice_make3`'s `ownSliceCapZero` would say nothing more). -/
theorem wp_slice_make2 {st t : go.GoType} [st ↓u go.SliceType t] [IntoValTyped (GF := GF) V t]
    (len : w64) :
    {{ (⌜0 ≤ sint.Z len⌝ : IProp GF) }}
      (App (Val #(functions go.make2 [st])) (Val #len)) @ s; E
    {{ (sl : GoSlice), RET #sl;
        sl ↦* (List.replicate (sint.nat len) (zero_val V)) ∗ ownSliceCap V sl (DFrac.own 1) }} := by
  wp_start as %Hlen
  wp_apply wp_slice_make3 len len ⟨Hlen, Int.le_refl _⟩ as %sl ⟨Hsl, Hcap, _⟩
  iapply HΦ
  iframe

theorem wp_load_slice_index {t : go.GoType} [IntoValTyped (GF := GF) V t] (sl : GoSlice) (i : Int)
    (vs : List V) (dq : DFrac) (v : V) (hpos : 0 ≤ i) :
    {{ (sl ↦*{dq} vs ∗ ⌜vs[i.toNat]? = some v⌝ : IProp GF) }}
      (App (Val (GoInstruction (GoLoad t))) (Val #(sliceIndexRef V i sl))) @ s; E
    {{ RET #v; sl ↦*{dq} vs }} := by
  iintro %Φ ⟨Hs, %Hlookup⟩ HΦ
  icases ownSlice_elem_acc i v sl dq vs hpos Hlookup $$ Hs with ⟨Hv, Hs⟩
  wp_apply IntoValTyped.wp_load (t := t) _ _ _ $$ Hv as Hv
  iapply HΦ
  ihave Hs := Hs $$ Hv
  rw [list_set_lookup_self vs i.toNat v Hlookup]
  iexact Hs

theorem wp_store_slice_index {t : go.GoType} [IntoValTyped (GF := GF) V t] (sl : GoSlice) (i : Int)
    (vs : List V) (v' : V) :
    {{ (sl ↦* vs ∗ ⌜0 ≤ i ∧ i < vs.length⌝ : IProp GF) }}
      (App (Val (GoInstruction (GoStore t))) (Val (PairV #(sliceIndexRef V i sl) #v'))) @ s; E
    {{ RET #(); sl ↦* vs.set i.toNat v' }} := by
  iintro %Φ ⟨Hs, %Hb⟩ HΦ
  obtain ⟨v, Hv⟩ : ∃ v, vs[i.toNat]? = some v := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  icases ownSlice_elem_acc i v sl _ vs Hb.1 Hv $$ Hs with ⟨Hv, Hs⟩
  wp_apply IntoValTyped.wp_store (t := t) _ _ _ $$ Hv as Hv
  iapply HΦ
  iapply Hs $$ Hv

/-- The front-to-back loop of `copy`, on separately owned slices. -/
theorem wp_copyForward {st t : go.GoType} [st ↓u go.SliceType t] [IntoValTyped (GF := GF) V t]
    (sl : GoSlice) (vs : List V) (sl2 : GoSlice) (vs' : List V) (dq : DFrac) :
    {{ (sl ↦* vs ∗ sl2 ↦*{dq} vs' : IProp GF) }}
      (App (App (Val (slice.copyForward st t)) (Val #sl)) (Val #sl2)) @ s; E
    {{ (n : w64), RET #n; ⌜sint.Z n = min vs.length vs'.length⌝ ∗
        sl ↦* (vs'.take vs.length ++ vs.drop vs'.length) ∗ sl2 ↦*{dq} vs' }} := by
  iintro %Φ ⟨Hs1, Hs2⟩ HΦ
  unfold slice.copyForward
  wp_call
  ihave %Hlen1 := ownSlice_len _ _ _ $$ Hs1
  ihave %Hlen2 := ownSlice_len _ _ _ $$ Hs2
  wp_auto
  ihave IH : (∃ i : w64,
      "Hs1" ∷ sl ↦* (vs'.take (sint.nat i) ++ vs.drop (sint.nat i)) ∗
      "Hs2" ∷ sl2 ↦*{dq} vs' ∗
      "i" ∷ i_ptr ↦ i ∗
      "%Hi" ∷ ⌜0 ≤ sint.Z i ∧ sint.Z i ≤ sint.Z sl.len ∧ sint.Z i ≤ sint.Z sl2.len⌝ : IProp GF)
    $$ [Hs1 Hs2 i]
  · iexists (zero_val w64)
    have h0 : sint.nat (zero_val w64 : w64) = 0 := rfl
    simp only [h0, List.take_zero, List.drop_zero, List.nil_append]
    iframe
    ipureintro; simp only [zero_val, ZeroVal.zeroValDef]; word
  wp_for IH
  wp_if_destruct
  · rename_i Hif1
    wp_if_destruct
    · rename_i Hif2
      rw [ite_eq_left ⟨Hi.1, Hif2⟩]
      wp_auto
      rw [ite_eq_left ⟨Hi.1, Hif⟩]
      list_elem vs' (sint.nat i) as y
      wp_apply wp_load_slice_index sl2 (sint.Z i) vs' dq y Hi.1 $$ [Hs2] with Hs2
      · isplitl [Hs2]
        · iexact Hs2
        · ipureintro; exact Hy_lookup
      wp_apply wp_store_slice_index sl (sint.Z i) _ y $$ [Hs1] with Hs1
      · iframe Hs1; ipureintro; simp only [List.length_append, List.length_take, List.length_drop]; word
      wp_for_post
      iframe
      iexists (i + W64 1)
      have hn : sint.nat (i + W64 1) = sint.nat i + 1 := by word
      have hz : (sint.Z i).toNat = sint.nat i := rfl
      rw [hn, ← list_copy_step vs vs' (sint.nat i) y (by word) Hy_lookup, ← hz]
      iframe
      ipureintro; word
    · iapply HΦ
      have heq : vs'.take (sint.nat i) ++ vs.drop (sint.nat i) =
          vs'.take vs.length ++ vs.drop vs'.length := by
        have h1 : sint.nat i = vs'.length := by word
        rw [h1, List.take_length, List.take_of_length_le (by word)]
      rw [heq]
      iframe
      ipureintro; word
  · iapply HΦ
    have heq : vs'.take (sint.nat i) ++ vs.drop (sint.nat i) =
        vs'.take vs.length ++ vs.drop vs'.length := by
      have h1 : sint.nat i = vs.length := by word
      rw [h1, List.drop_length, List.drop_of_length_le (by word)]
    rw [heq]
    iframe
    ipureintro; word

/-- `copyForward` copies nothing when either slice is empty: it needs no ownership. -/
theorem wp_copyForward_len_zero {st t : go.GoType} [st ↓u go.SliceType t]
    [IntoValTyped (GF := GF) V t] (sl sl2 : GoSlice) (h : sl.len = W64 0 ∨ sl2.len = W64 0) :
    {{ (True : IProp GF) }}
      (App (App (Val (slice.copyForward st t)) (Val #sl)) (Val #sl2)) @ s; E
    {{ RET #(W64 0); True }} := by
  iintro %Φ - HΦ
  unfold slice.copyForward
  wp_call
  wp_auto
  wp_for
  have hz : (zero_val w64 : w64) = W64 0 := rfl
  wp_if_destruct
  · wp_if_destruct
    · exfalso; rcases h with h | h <;> word
    · rw [hz]; iapply HΦ; itrivial
  · rw [hz]; iapply HΦ; itrivial

/-- `copy(dst, src)` from an empty `src` copies nothing: it needs no ownership. -/
theorem wp_slice_copy_of_len_zero {st t : go.GoType} [st ↓u go.SliceType t]
    [IntoValTyped (GF := GF) V t] (sl sl2 : GoSlice) (h : sl2.len = W64 0) :
    {{ (True : IProp GF) }}
      (App (App (Val #(functions go.copy [st])) (Val #sl)) (Val #sl2)) @ s; E
    {{ RET #(W64 0); True }} := by
  wp_start
  rw [h]
  wp_apply wp_slice_make2 (V := V) (W64 0) $$ [] as %tmp ⟨Htmp, _⟩
  · ipureintro; decide
  ihave %Hlen := ownSlice_len _ _ _ $$ Htmp
  have htmp : tmp.len = W64 0 := by
    simp only [List.length_replicate] at Hlen; word
  wp_apply wp_copyForward_len_zero (V := V) tmp sl2 (.inr h)
  wp_apply wp_copyForward_len_zero (V := V) sl tmp (.inr htmp)
  iapply HΦ; itrivial

/-- `copy(dst, src)` on separately owned slices (for overlapping ones, see
`wp_slice_copy_within`). -/
theorem wp_slice_copy_int {st t : go.GoType} [st ↓u go.SliceType t] [IntoValTyped (GF := GF) V t]
    (sl : GoSlice) (vs : List V) (sl2 : GoSlice) (vs' : List V) (dq : DFrac) :
    {{ (sl ↦* vs ∗ sl2 ↦*{dq} vs' : IProp GF) }}
      (App (App (Val #(functions go.copy [st])) (Val #sl)) (Val #sl2)) @ s; E
    {{ (n : w64), RET #n; ⌜sint.Z n = min vs.length vs'.length⌝ ∗
        sl ↦* (vs'.take vs.length ++ vs.drop vs'.length) ∗ sl2 ↦*{dq} vs' }} := by
  wp_start as ⟨Hs1, Hs2⟩
  ihave %Hlen2 := ownSlice_len _ _ _ $$ Hs2
  wp_apply wp_slice_make2 (V := V) sl2.len $$ [] as %tmp ⟨Htmp, _⟩
  · ipureintro; exact Hlen2.2
  wp_apply wp_copyForward tmp _ sl2 vs' dq $$ [Htmp Hs2] as %n1 ⟨_, Htmp, Hs2⟩
  · iframe
  have e : vs'.take (List.replicate (sint.nat sl2.len) (zero_val V)).length ++
      (List.replicate (sint.nat sl2.len) (zero_val V)).drop vs'.length = vs' := by
    rw [List.length_replicate, ← Hlen2.1, List.take_length, List.drop_replicate, Nat.sub_self,
      List.replicate_zero, List.append_nil]
  rw [e]
  wp_apply wp_copyForward sl vs tmp vs' (DFrac.own 1) $$ [Hs1 Htmp] as %n ⟨%Hn, Hs1, _⟩
  · iframe
  iapply HΦ
  iframe
  ipureintro; exact Hn

/-- `copy(dst, src)` on separately owned slices, with the count as a natural number (see
`wp_slice_copy_int`, which also says it is not negative). -/
theorem wp_slice_copy {st t : go.GoType} [st ↓u go.SliceType t] [IntoValTyped (GF := GF) V t]
    (sl : GoSlice) (vs : List V) (sl2 : GoSlice) (vs' : List V) (dq : DFrac) :
    {{ (sl ↦* vs ∗ sl2 ↦*{dq} vs' : IProp GF) }}
      (App (App (Val #(functions go.copy [st])) (Val #sl)) (Val #sl2)) @ s; E
    {{ (n : w64), RET #n; ⌜sint.nat n = min vs.length vs'.length⌝ ∗
        sl ↦* (vs'.take vs.length ++ vs.drop vs'.length) ∗ sl2 ↦*{dq} vs' }} := by
  iintro %Φ Hpre HΦ
  wp_apply wp_slice_copy_int sl vs sl2 vs' dq $$ Hpre as %n ⟨%Hn, Hs1, Hs2⟩
  iapply HΦ
  iframe
  ipureintro; rw [show sint.nat n = (sint.Z n).toNat from rfl, Hn]; simp

theorem list_slice3 {A : Type} (l1 l2 l3 : List A) (a b : Nat) (h1 : l1.length = a)
    (h2 : l2.length = b - a) (hab : a ≤ b) :
    (l1 ++ l2 ++ l3).take a = l1 ∧ subslice a b (l1 ++ l2 ++ l3) = l2 ∧
      (l1 ++ l2 ++ l3).drop b = l3 := by
  subst h1
  refine ⟨by simp, ?_, ?_⟩
  · simp only [subslice, List.append_assoc, List.take_append, List.drop_append,
      List.take_of_length_le (show l1.length ≤ b by omega), List.drop_length,
      List.nil_append, Nat.sub_self, List.drop_zero]
    rw [h2, Nat.sub_self, List.take_zero, Nat.zero_sub, List.drop_zero, List.append_nil,
      List.take_of_length_le (by omega)]
  · rw [List.append_assoc, List.drop_append, List.drop_of_length_le (by omega), List.nil_append,
      List.drop_append, List.drop_of_length_le (by omega), List.nil_append, h2,
      show b - l1.length - (b - l1.length) = 0 by omega, List.drop_zero]

/-- `copy(s[a:b], s[c:d])`: a copy between two parts of the same slice, which may
overlap (`copy` is a memmove), e.g. `copy(s[i+1:], s[i:])` shifting the tail right.
`s[a:b]` becomes what `wp_slice_copy` says, of the old `s[c:d]`. -/
theorem wp_slice_copy_within {st t : go.GoType} [st ↓u go.SliceType t]
    [IntoValTyped (GF := GF) V t] (sl : GoSlice) (vs : List V) (a b c d : w64)
    (hab : 0 ≤ sint.Z a ∧ sint.Z a ≤ sint.Z b ∧ sint.Z b ≤ sint.Z sl.len)
    (hcd : 0 ≤ sint.Z c ∧ sint.Z c ≤ sint.Z d ∧ sint.Z d ≤ sint.Z sl.len) :
    {{ (sl ↦* vs : IProp GF) }}
      (App (App (Val #(functions go.copy [st])) (Val #(slice.slice sl V a b)))
        (Val #(slice.slice sl V c d))) @ s; E
    {{ (n : w64), RET #n;
        ⌜sint.nat n = min (sint.nat b - sint.nat a) (sint.nat d - sint.nat c)⌝ ∗
        sl ↦* (vs.take (sint.nat a) ++
          ((subslice (sint.nat c) (sint.nat d) vs).take (sint.nat b - sint.nat a) ++
            (subslice (sint.nat a) (sint.nat b) vs).drop (sint.nat d - sint.nat c)) ++
          vs.drop (sint.nat b)) }} := by
  wp_start as Hs
  ihave %Hlen := ownSlice_len _ _ _ $$ Hs
  -- read `s[c:d]` into the buffer
  icases (ownSlice_slice c d sl _ vs hcd).1 $$ Hs with ⟨Hc1, Hc2, Hc3⟩
  ihave %Hlenc := ownSlice_len _ _ _ $$ Hc2
  simp only [slice.slice] at Hlenc
  wp_apply wp_slice_make2 (V := V) (d - c) $$ [] as %tmp ⟨Htmp, _⟩
  · ipureintro; exact Hlenc.2
  wp_apply wp_copyForward tmp _ _ _ (DFrac.own 1) $$ [Htmp Hc2] as %n1 ⟨_, Htmp, Hc2⟩
  · iframe
  have e : ∀ l : List V, l.length = sint.nat (d - c) →
      l.take (List.replicate (sint.nat (d - c)) (zero_val V)).length ++
      (List.replicate (sint.nat (d - c)) (zero_val V)).drop l.length = l := by
    intro l hl
    rw [List.length_replicate, ← hl, List.take_length, List.drop_replicate, Nat.sub_self,
      List.replicate_zero, List.append_nil]
  rw [e _ Hlenc.1]
  ihave Hs := (ownSlice_slice c d sl _ vs hcd).2 $$ [Hc1 Hc2 Hc3]
  · iframe
  -- write the buffer into `s[a:b]`
  icases (ownSlice_slice a b sl _ vs hab).1 $$ Hs with ⟨Ha1, Ha2, Ha3⟩
  wp_apply wp_copyForward _ _ tmp _ (DFrac.own 1) $$ [Ha2 Htmp] as %n ⟨%Hn, Ha2, _⟩
  · iframe
  iapply HΦ
  have hla : (subslice (sint.nat a) (sint.nat b) vs).length = sint.nat b - sint.nat a := by
    simp only [subslice, List.length_drop, List.length_take]; word
  have hlc : (subslice (sint.nat c) (sint.nat d) vs).length = sint.nat d - sint.nat c := by
    simp only [subslice, List.length_drop, List.length_take]; word
  rw [hla, hlc] at Hn ⊢
  isplitr
  · ipureintro; rw [show sint.nat n = (sint.Z n).toNat from rfl, Hn]; simp
  have hlt : (vs.take (sint.nat a)).length = sint.nat a := by
    simp only [List.length_take]; word
  have hmid : ((subslice (sint.nat c) (sint.nat d) vs).take (sint.nat b - sint.nat a) ++
      (subslice (sint.nat a) (sint.nat b) vs).drop (sint.nat d - sint.nat c)).length =
      sint.nat b - sint.nat a := by
    simp only [List.length_append, List.length_take, List.length_drop, hla, hlc]; omega
  iapply (ownSlice_slice a b sl _ _ hab).2
  obtain ⟨h1, h2, h3⟩ := list_slice3 (vs.take (sint.nat a)) _ (vs.drop (sint.nat b)) _ _ hlt hmid
    (by word)
  rw [h1, h2, h3]
  iframe

theorem wp_slice_clear {st t : go.GoType} [st ↓u go.SliceType t] [IntoValTyped (GF := GF) V t]
    (sl : GoSlice) (vs : List V) :
    {{ (sl ↦* vs : IProp GF) }}
      (App (Val #(functions go.clear [st])) (Val #sl)) @ s; E
    {{ RET #(); sl ↦* List.replicate vs.length (zero_val V) }} := by
  wp_start as Hs
  ihave %Hlen := ownSlice_len _ _ _ $$ Hs
  wp_apply wp_slice_make2 (V := V) sl.len $$ [] with %zsl ⟨Hz, _⟩
  · ipureintro; exact Hlen.2
  wp_apply wp_slice_copy sl vs zsl (List.replicate (sint.nat sl.len) (zero_val V)) (DFrac.own 1) $$ [Hs Hz] with %n ⟨%Hn, Hs, _⟩
  · iframe Hs Hz
  iapply HΦ
  have heq : (List.replicate (sint.nat sl.len) (zero_val V)).take vs.length ++
      vs.drop (List.replicate (sint.nat sl.len) (zero_val V)).length =
      List.replicate vs.length (zero_val V) := by
    rw [List.length_replicate, ← Hlen.1, List.drop_length, List.append_nil, List.take_replicate,
      Nat.min_self]
  rw [heq]
  iexact Hs

theorem ownSlice_update_to_dfrac (dq : DFrac) (sl : GoSlice) (vs : List V) (hvalid : ✓ dq) :
    (sl ↦* vs : IProp GF) ⊢ |==> sl ↦*{dq} vs :=
  dfractional_update_to_dfrac (fun dq => sl ↦*{dq} vs) dq hvalid

set_option linter.iris.style.nameCheck false in
theorem wp_new_cap (l : w64) :
    {{ (True : IProp GF) }} (App (Val slice._new_cap) (Val #l)) @ s; E
    {{ (cap : w64), RET #cap; ⌜sint.Z l ≤ sint.Z cap⌝ }} := by
  iintro %Φ _ HΦ
  wp_call
  wp_apply wp_ArbitraryInt with %x _
  wp_if_destruct
  · iapply HΦ; ipureintro; word
  · iapply HΦ; ipureintro; word

/-- `append(sl, sl2)` when the result fits in `sl`'s capacity: a `copy` of `sl2` into
`sl[len(sl):len(sl)+len(sl2)]`, returning `sl[:len(sl)+len(sl2)]`. Nothing is owned
here: the copy's spec decides what is needed, so `sl2` may be separate
(`wp_slice_copy`) or lie inside the same array, even in the capacity it is copied
into (`wp_slice_copy_within`; `wp_slice_delete`). The copy must return a value, not a
panic (a `RET #n` spec gives `⌜v.isPanic = false⌝` by `isPanic_intoVal`), after which
`Φ` may be reached through an update. -/
theorem wp_slice_append_fits {st t : go.GoType} [st ↓u go.SliceType t]
    [IntoValTyped (GF := GF) V t] (sl sl2 : GoSlice) (Φ : val → IProp GF)
    (hlen : 0 ≤ sint.Z sl.len ∧ 0 ≤ sint.Z sl2.len)
    (hfit : sint.Z sl.len + sint.Z sl2.len ≤ sint.Z sl.cap) :
    WP (App (App (Val #(functions go.copy [st]))
          (Val #(slice.slice sl V sl.len (sl.len + sl2.len)))) (Val #sl2)) @ s; E
      {{ v, ⌜v.isPanic = false⌝ ∗ |={E}=> Φ #(slice.slice sl V (W64 0) (sl.len + sl2.len)) }} ⊢
    WP (App (App (Val #(functions go.append [st])) (Val #sl)) (Val #sl2)) @ s; E {{ Φ }} := by
  iintro HΦ
  wp_func_call
  wp_call
  wp_apply wp_sumAssumeNoOverflowSigned with %Hoverflow
  wp_if_destruct
  · rw [ite_eq_left ⟨by word, by word, Hif⟩]
    wp_auto
    rw [ite_eq_left (by (try simp only [slice.slice]); word)]
    wp_auto
    rw [slice_slice sl (W64 0) (sl.len + sl2.len) sl.len (sl.len + sl2.len) (by word)]
    have h0 : ∀ x : w64, W64 0 + x = x := fun x => by word
    simp only [h0]
    wp_bind (App (App (Val #(functions go.copy [st]))
      (Val #(slice.slice sl V sl.len (sl.len + sl2.len)))) (Val #sl2))
    wp_apply_core wp_wand $$ HΦ
    iintro %v ⟨%Hv, HΦ⟩
    imod HΦ
    wp_pures
    iexact HΦ
  · exfalso; word

/-- `append(sl, sl2)` when the result does not fit in `sl`'s capacity: a new slice
of length `len(sl)+len(sl2)` (with some larger capacity, holding zero values: the new
array is `make`'s), `sl` copied to its start and `sl2` after it. As in
`wp_slice_append_fits`, each copy must return a value, not a panic, and `Φ` may be
reached through an update. -/
theorem wp_slice_append_grow {st t : go.GoType} [st ↓u go.SliceType t]
    [IntoValTyped (GF := GF) V t] (sl sl2 : GoSlice) (Φ : val → IProp GF)
    (hlen : 0 ≤ sint.Z sl.len ∧ 0 ≤ sint.Z sl2.len)
    (hgrow : sint.Z sl.cap < sint.Z sl.len + sint.Z sl2.len) :
    (∀ nsl : GoSlice, ⌜sint.Z sl.len + sint.Z sl2.len < 2 ^ 63⌝ -∗
      nsl ↦* List.replicate (sint.nat (sl.len + sl2.len)) (zero_val V) -∗
      ownSliceCapZero V nsl (DFrac.own 1) -∗
      WP (App (App (Val #(functions go.copy [st])) (Val #nsl)) (Val #sl)) @ s; E
        {{ v, ⌜v.isPanic = false⌝ ∗ WP (App (App (Val #(functions go.copy [st]))
            (Val #(slice.slice nsl V sl.len (sl.len + sl2.len)))) (Val #sl2)) @ s; E
          {{ v', ⌜v'.isPanic = false⌝ ∗ |={E}=> Φ #nsl }} }}) ⊢
    WP (App (App (Val #(functions go.append [st])) (Val #sl)) (Val #sl2)) @ s; E {{ Φ }} := by
  iintro HΦ
  wp_func_call
  wp_call
  wp_apply wp_sumAssumeNoOverflowSigned with %Hoverflow
  wp_if_destruct
  · exfalso; word
  · wp_apply wp_new_cap with %cap %Hcap_ge
    wp_apply wp_slice_make3 (V := V) (sl.len + sl2.len) cap ⟨by word, Hcap_ge⟩
      with %nsl ⟨Hnew, Hnew_cap, %Hcap⟩
    ispecialize HΦ $$ %nsl %Hoverflow.2 Hnew Hnew_cap
    wp_bind (App (App (Val #(functions go.copy [st])) (Val #nsl)) (Val #sl))
    wp_apply_core wp_wand $$ HΦ
    iintro %v ⟨%Hv, HΦ⟩
    wp_auto
    rw [ite_eq_left ⟨by word, by word, by rw [Hcap]; exact Hcap_ge⟩]
    wp_auto
    wp_bind (App (App (Val #(functions go.copy [st]))
      (Val #(slice.slice nsl V sl.len (sl.len + sl2.len)))) (Val #sl2))
    wp_apply_core wp_wand $$ HΦ
    iintro %v' ⟨%Hv', HΦ⟩
    imod HΦ
    wp_auto
    iexact HΦ

include preSem in
/-- `sl[0:N]` of a non-nil slice is not nil: it has `sl`'s pointer and capacity, and a
nil-pointer, capacity-`0` slice has length `0`, so it would be nil itself. -/
theorem slice_slice_zero_ne_nil (sl : GoSlice) (N : w64)
    (hwf : 0 ≤ sint.Z sl.len ∧ sint.Z sl.len ≤ sint.Z sl.cap) :
    sl ≠ slice.nil → slice.slice sl V (W64 0) N ≠ slice.nil := by
  intro hsl hnil
  have hp := congrArg (fun s : GoSlice => s.ptr) hnil
  have hc := congrArg (fun s : GoSlice => s.cap) hnil
  simp only [slice.slice, sliceIndexRef] at hp hc
  rw [show sint.Z (W64 0) = 0 by decide, go.arrayIndexRef_0] at hp
  have hc' : sl.cap = W64 0 := by
    have : (slice.nil : GoSlice).cap = W64 0 := rfl
    rw [this] at hc; word
  have hl : sl.len = W64 0 := by
    have : sint.Z sl.cap = 0 := by rw [hc']; rfl
    word
  apply hsl
  have hp' : sl.ptr = null := hp
  cases sl
  simp only at hp' hc' hl
  subst hp' hc' hl
  rfl

/-- `append` onto a destination whose elements are held at any fraction `dq_s`.
Go's `append` writes only the capacity slack past `len(s)` when it appends in
place, and only reads the old elements when it reallocates, so only the slack
has to be owned. `✓ dq_s` is needed because `s ↦*{dq_s} []` holds no resource
(the slice may be nil), so it says nothing about `dq_s`; the appended elements
are then handed back at `dq_s`. -/
theorem wp_slice_append_dfrac_nn {st t : go.GoType} [st ↓u go.SliceType t]
    [IntoValTyped (GF := GF) V t]
    (sl : GoSlice) (vs : List V) (dq_s : DFrac) (sl2 : GoSlice) (vs' : List V) (dq : DFrac) :
    {{ (sl ↦*{dq_s} vs ∗ ownSliceCap V sl (DFrac.own 1) ∗ sl2 ↦*{dq} vs' ∗ ⌜✓ dq_s⌝ : IProp GF) }}
      (App (App (Val #(functions go.append [st])) (Val #sl)) (Val #sl2)) @ s; E
    {{ (s' : GoSlice), RET #s';
        s' ↦*{dq_s} (vs ++ vs') ∗ ownSliceCap V s' (DFrac.own 1) ∗ sl2 ↦*{dq} vs' ∗
        ⌜sl ≠ slice.nil → s' ≠ slice.nil⌝ }} := by
  wp_start_folded as ⟨Hs, Hcap, Hs2, %Hdq⟩
  ihave %Hlen := ownSlice_len _ _ _ $$ Hs
  ihave %Hlen2 := ownSlice_len _ _ _ $$ Hs2
  ihave %Hwf1 := ownSlice_wf _ _ _ $$ Hs
  by_cases hfit : sint.Z sl.len + sint.Z sl2.len ≤ sint.Z sl.cap
  · iapply wp_slice_append_fits sl sl2 _ ⟨Hlen.2, Hlen2.2⟩ hfit
    -- the slack up to `sl.len + sl2.len`, at full ownership; the old elements
    -- stay where they are, at `dq_s`
    icases ownSliceCap_split (V := V) (sl.len + sl2.len) sl $$ [Hcap] with ⟨%vs'', Hs_new, Hcap⟩
    · iframe Hcap; ipureintro; constructor <;> word
    ihave %Hlen3 := ownSlice_len _ _ _ $$ Hs_new
    wp_apply +noauto wp_slice_copy _ _ sl2 vs' dq $$ [Hs_new Hs2] with %n ⟨%Hn, Hs_new, Hs2⟩
    · iframe Hs_new Hs2
    have hd : vs''.length = vs'.length := by
      rw [Hlen3.1]; simp only [slice.slice]; word
    rw [hd, List.take_length, List.drop_of_length_le (l := vs'') (i := vs'.length) (by omega),
      List.append_nil]
    isplitl []
    · ipureintro; exact isPanic_intoVal _
    imod ownSlice_update_to_dfrac (GF := GF) dq_s _ _ Hdq $$ Hs_new with Hs_new
    imodintro
    iapply HΦ
    iframe Hs2
    isplitl [Hs Hs_new]
    · iapply ownSlice_combine sl.len sl _ vs vs' (W64 0) (sl.len + sl2.len)
        ⟨by word, by word, by word, by word⟩ $$ [Hs] Hs_new
      iapply (ownSlice_trivial_slice sl _ vs).1 $$ Hs
    isplitl [Hcap]
    · iapply ownSliceCap_slice_change_first sl sl.len (W64 0) (sl.len + sl2.len) _
        ⟨by word, by word, by word, by word, by word⟩ $$ Hcap
    · ipureintro
      exact slice_slice_zero_ne_nil (GF := GF) (V := V) sl _ Hwf1
  · iapply wp_slice_append_grow sl sl2 _ ⟨Hlen.2, Hlen2.2⟩ (by omega)
    iintro %nsl %Hoverflow Hnew Hnew_cap
    ihave Hnew_cap := ownSliceCapZero_ownSliceCap _ $$ Hnew_cap
    ihave %Hsl_len := ownSlice_len _ _ _ $$ Hnew
    simp only [List.length_replicate] at Hsl_len
    wp_apply wp_slice_copy nsl _ sl vs dq_s $$ [Hnew Hs] with %n' ⟨%Hn', Hnew, _⟩
    · iframe Hnew Hs
    isplitl []
    · ipureintro; exact isPanic_intoVal _
    icases (ownSlice_slice sl.len (sl.len + sl2.len) nsl _ _ ⟨by word, by word, by word⟩).1 $$ Hnew
      with ⟨Hnew1, Hnew2, _⟩
    wp_apply +noauto wp_slice_copy _ _ sl2 vs' dq $$ [Hnew2 Hs2] with %n'' ⟨%Hn'', Hnew2, Hs2⟩
    · iframe Hnew2 Hs2
    have hN : sint.nat (sl.len + sl2.len) = vs.length + vs'.length := by word
    have ha : (vs.take (List.replicate (sint.nat (sl.len + sl2.len)) (zero_val V)).length ++
        (List.replicate (sint.nat (sl.len + sl2.len)) (zero_val V)).drop vs.length).take
          (sint.nat sl.len) = vs := by
      rw [List.length_replicate, List.take_of_length_le (l := vs) (i := sint.nat (sl.len + sl2.len)) (by omega),
        show sint.nat sl.len = vs.length from Hlen.1.symm, List.take_left]
    have hb : (subslice (sint.nat sl.len) (sint.nat (sl.len + sl2.len))
        (vs.take (List.replicate (sint.nat (sl.len + sl2.len)) (zero_val V)).length ++
          (List.replicate (sint.nat (sl.len + sl2.len)) (zero_val V)).drop vs.length)).length =
        vs'.length := by
      simp only [subslice, List.length_drop, List.length_take, List.length_append,
        List.length_replicate]
      omega
    rw [ha, hb, List.take_length, List.drop_of_length_le (i := vs'.length) (by omega),
      List.append_nil]
    have hnl : nsl.len = sl.len + sl2.len := by word
    have hs : slice.slice nsl V (W64 0) (sl.len + sl2.len) = nsl := by
      rw [← hnl]; exact (slice_slice_trivial nsl).symm
    ihave H := ownSlice_combine sl.len nsl _ vs vs' (W64 0) (sl.len + sl2.len)
      ⟨by word, by word, by word, by word⟩ $$ Hnew1 Hnew2
    rw [hs]
    isplitl []
    · ipureintro; exact isPanic_intoVal _
    imod ownSlice_update_to_dfrac (GF := GF) dq_s _ _ Hdq $$ H with H
    imodintro
    iapply HΦ
    iframe Hs2 Hnew_cap H
    ipureintro
    intro _ hnil
    have h0 := congrArg (fun s : GoSlice => sint.Z s.len) hnil
    simp only [hnl] at h0
    have : sint.Z (slice.nil : GoSlice).len = 0 := by decide
    rw [this] at h0
    have ⟨hc, _⟩ := Hwf1
    word

/-- `wp_slice_append_dfrac_nn` without its last conjunct. -/
theorem wp_slice_append_dfrac {st t : go.GoType} [st ↓u go.SliceType t]
    [IntoValTyped (GF := GF) V t]
    (sl : GoSlice) (vs : List V) (dq_s : DFrac) (sl2 : GoSlice) (vs' : List V) (dq : DFrac) :
    {{ (sl ↦*{dq_s} vs ∗ ownSliceCap V sl (DFrac.own 1) ∗ sl2 ↦*{dq} vs' ∗ ⌜✓ dq_s⌝ : IProp GF) }}
      (App (App (Val #(functions go.append [st])) (Val #sl)) (Val #sl2)) @ s; E
    {{ (s' : GoSlice), RET #s';
        s' ↦*{dq_s} (vs ++ vs') ∗ ownSliceCap V s' (DFrac.own 1) ∗ sl2 ↦*{dq} vs' }} := by
  wp_start_folded as ⟨Hs, Hcap, Hs2, %Hdq⟩
  wp_apply wp_slice_append_dfrac_nn sl vs dq_s sl2 vs' dq $$ [Hs Hcap Hs2]
    as %s' ⟨Hs', Hcap', Hs2, -⟩
  · iframe Hs Hcap Hs2; ipureintro; exact Hdq
  iapply HΦ
  iframe

/-- `wp_slice_append`, adding that `append` gives a non-nil slice when its first argument is
not nil: in place, the result has its array and capacity; reallocated, its length is
positive. -/
theorem wp_slice_append_nn {st t : go.GoType} [st ↓u go.SliceType t]
    [IntoValTyped (GF := GF) V t]
    (sl : GoSlice) (vs : List V) (sl2 : GoSlice) (vs' : List V) (dq : DFrac) :
    {{ (sl ↦* vs ∗ ownSliceCap V sl (DFrac.own 1) ∗ sl2 ↦*{dq} vs' : IProp GF) }}
      (App (App (Val #(functions go.append [st])) (Val #sl)) (Val #sl2)) @ s; E
    {{ (s' : GoSlice), RET #s';
        s' ↦* (vs ++ vs') ∗ ownSliceCap V s' (DFrac.own 1) ∗ sl2 ↦*{dq} vs' ∗
        ⌜sl ≠ slice.nil → s' ≠ slice.nil⌝ }} := by
  iintro %Φ ⟨Hs, Hcap, Hs2⟩ HΦ
  iapply wp_slice_append_dfrac_nn sl vs (DFrac.own 1) sl2 vs' dq $$ [Hs Hcap Hs2] HΦ
  iframe Hs Hcap Hs2
  ipureintro; exact DFrac.valid_own_one

theorem wp_slice_append {st t : go.GoType} [st ↓u go.SliceType t] [IntoValTyped (GF := GF) V t]
    (sl : GoSlice) (vs : List V) (sl2 : GoSlice) (vs' : List V) (dq : DFrac) :
    {{ (sl ↦* vs ∗ ownSliceCap V sl (DFrac.own 1) ∗ sl2 ↦*{dq} vs' : IProp GF) }}
      (App (App (Val #(functions go.append [st])) (Val #sl)) (Val #sl2)) @ s; E
    {{ (s' : GoSlice), RET #s';
        s' ↦* (vs ++ vs') ∗ ownSliceCap V s' (DFrac.own 1) ∗ sl2 ↦*{dq} vs' }} := by
  iintro %Φ ⟨Hs, Hcap, Hs2⟩ HΦ
  iapply wp_slice_append_dfrac sl vs (DFrac.own 1) sl2 vs' dq $$ [Hs Hcap Hs2] HΦ
  iframe Hs Hcap Hs2
  ipureintro; exact DFrac.valid_own_one

/-- `wp_slice_append`, with a way back: Go's `append` leaves the old slice's elements
where they are (it writes only the capacity past `len(sl)`, or copies into a new array),
so the old slice and its capacity can be recovered from the new ones -- by splitting
the new slice at `len(sl)` and returning the rest to the capacity, or, when `append`
reallocated, by keeping the old ones. -/
theorem wp_slice_append_undo {st t : go.GoType} [st ↓u go.SliceType t]
    [IntoValTyped (GF := GF) V t]
    (sl : GoSlice) (vs : List V) (sl2 : GoSlice) (vs' : List V) (dq : DFrac) :
    {{ (sl ↦* vs ∗ ownSliceCap V sl (DFrac.own 1) ∗ sl2 ↦*{dq} vs' : IProp GF) }}
      (App (App (Val #(functions go.append [st])) (Val #sl)) (Val #sl2)) @ s; E
    {{ (s' : GoSlice), RET #s';
        s' ↦* (vs ++ vs') ∗ ownSliceCap V s' (DFrac.own 1) ∗ sl2 ↦*{dq} vs' ∗
        (s' ↦* (vs ++ vs') ∗ ownSliceCap V s' (DFrac.own 1) -∗
          sl ↦* vs ∗ ownSliceCap V sl (DFrac.own 1)) }} := by
  wp_start_folded as ⟨Hs, Hcap, Hs2⟩
  ihave %Hlen := ownSlice_len _ _ _ $$ Hs
  ihave %Hlen2 := ownSlice_len _ _ _ $$ Hs2
  ihave %Hwf1 := ownSlice_wf _ _ _ $$ Hs
  by_cases hfit : sint.Z sl.len + sint.Z sl2.len ≤ sint.Z sl.cap
  · iapply wp_slice_append_fits sl sl2 _ ⟨Hlen.2, Hlen2.2⟩ hfit
    icases ownSliceCap_split (V := V) (sl.len + sl2.len) sl $$ [Hcap] with ⟨%vs'', Hs_new, Hcap⟩
    · iframe Hcap; ipureintro; constructor <;> word
    ihave %Hlen3 := ownSlice_len _ _ _ $$ Hs_new
    wp_apply +noauto wp_slice_copy _ _ sl2 vs' dq $$ [Hs_new Hs2] with %n ⟨%Hn, Hs_new, Hs2⟩
    · iframe Hs_new Hs2
    have hd : vs''.length = vs'.length := by
      rw [Hlen3.1]; simp only [slice.slice]; word
    rw [hd, List.take_length, List.drop_of_length_le (l := vs'') (i := vs'.length) (by omega),
      List.append_nil]
    isplitl []
    · ipureintro; exact isPanic_intoVal _
    imodintro
    iapply HΦ
    iframe Hs2
    isplitl [Hs Hs_new]
    · iapply ownSlice_combine sl.len sl _ vs vs' (W64 0) (sl.len + sl2.len)
        ⟨by word, by word, by word, by word⟩ $$ [Hs] Hs_new
      iapply (ownSlice_trivial_slice sl _ vs).1 $$ Hs
    isplitl [Hcap]
    · iapply ownSliceCap_slice_change_first sl sl.len (W64 0) (sl.len + sl2.len) _
        ⟨by word, by word, by word, by word, by word⟩ $$ Hcap
    · iintro ⟨Hn, Hc⟩
      iapply ownSlice_append_undo_in_place sl vs vs' (sl.len + sl2.len)
        ⟨Hlen.2, by word, by word⟩ Hlen.1
      iframe Hn Hc
  · iapply wp_slice_append_grow sl sl2 _ ⟨Hlen.2, Hlen2.2⟩ (by omega)
    iintro %nsl %Hoverflow Hnew Hnew_cap
    ihave Hnew_cap := ownSliceCapZero_ownSliceCap _ $$ Hnew_cap
    ihave %Hsl_len := ownSlice_len _ _ _ $$ Hnew
    simp only [List.length_replicate] at Hsl_len
    wp_apply wp_slice_copy nsl _ sl vs (DFrac.own 1) $$ [Hnew Hs] with %n' ⟨%Hn', Hnew, Hs⟩
    · iframe Hnew Hs
    isplitl []
    · ipureintro; exact isPanic_intoVal _
    icases (ownSlice_slice sl.len (sl.len + sl2.len) nsl _ _ ⟨by word, by word, by word⟩).1 $$ Hnew
      with ⟨Hnew1, Hnew2, _⟩
    wp_apply +noauto wp_slice_copy _ _ sl2 vs' dq $$ [Hnew2 Hs2] with %n'' ⟨%Hn'', Hnew2, Hs2⟩
    · iframe Hnew2 Hs2
    have hN : sint.nat (sl.len + sl2.len) = vs.length + vs'.length := by word
    have ha : (vs.take (List.replicate (sint.nat (sl.len + sl2.len)) (zero_val V)).length ++
        (List.replicate (sint.nat (sl.len + sl2.len)) (zero_val V)).drop vs.length).take
          (sint.nat sl.len) = vs := by
      rw [List.length_replicate, List.take_of_length_le (l := vs) (i := sint.nat (sl.len + sl2.len)) (by omega),
        show sint.nat sl.len = vs.length from Hlen.1.symm, List.take_left]
    have hb : (subslice (sint.nat sl.len) (sint.nat (sl.len + sl2.len))
        (vs.take (List.replicate (sint.nat (sl.len + sl2.len)) (zero_val V)).length ++
          (List.replicate (sint.nat (sl.len + sl2.len)) (zero_val V)).drop vs.length)).length =
        vs'.length := by
      simp only [subslice, List.length_drop, List.length_take, List.length_append,
        List.length_replicate]
      omega
    rw [ha, hb, List.take_length, List.drop_of_length_le (i := vs'.length) (by omega),
      List.append_nil]
    have hnl : nsl.len = sl.len + sl2.len := by word
    have hs : slice.slice nsl V (W64 0) (sl.len + sl2.len) = nsl := by
      rw [← hnl]; exact (slice_slice_trivial nsl).symm
    ihave H := ownSlice_combine sl.len nsl _ vs vs' (W64 0) (sl.len + sl2.len)
      ⟨by word, by word, by word, by word⟩ $$ Hnew1 Hnew2
    rw [hs]
    isplitl []
    · ipureintro; exact isPanic_intoVal _
    imodintro
    iapply HΦ
    iframe Hs2 Hnew_cap H
    iintro _
    iframe Hs Hcap

/-- An append that exceeds capacity leaves the original array intact,
including the precise values of its elements. -/
theorem wp_slice_append_realloc {st t : go.GoType} [st ↓u go.SliceType t]
    [IntoValTyped (GF := GF) V t]
    (sl : GoSlice) (vs : List V) (sl2 : GoSlice) (vs' : List V) (dq : DFrac)
    (hgrow : sint.Z sl.cap < sint.Z sl.len + sint.Z sl2.len) :
    {{ (sl ↦* vs ∗ ownSliceCap V sl (DFrac.own 1) ∗ sl2 ↦*{dq} vs' : IProp GF) }}
      (App (App (Val #(functions go.append [st])) (Val #sl)) (Val #sl2)) @ s; E
    {{ (s' : GoSlice), RET #s';
        s' ↦* (vs ++ vs') ∗ ownSliceCap V s' (DFrac.own 1) ∗ sl2 ↦*{dq} vs' ∗
        sl ↦* vs ∗ ownSliceCap V sl (DFrac.own 1) }} := by
  wp_start_folded as ⟨Hs, Hcap, Hs2⟩
  ihave %Hlen := ownSlice_len _ _ _ $$ Hs
  ihave %Hlen2 := ownSlice_len _ _ _ $$ Hs2
  iapply wp_slice_append_grow sl sl2 _ ⟨Hlen.2, Hlen2.2⟩ hgrow
  iintro %nsl %Hoverflow Hnew Hnew_cap
  ihave %Hsl_len := ownSlice_len _ _ _ $$ Hnew
  simp only [List.length_replicate] at Hsl_len
  wp_apply wp_slice_copy nsl _ sl vs (DFrac.own 1) $$ [Hnew Hs] with %n' ⟨%Hn', Hnew, Hs⟩
  · iframe Hnew Hs
  isplitl []
  · ipureintro; exact isPanic_intoVal _
  icases (ownSlice_slice sl.len (sl.len + sl2.len) nsl _ _ ⟨by word, by word, by word⟩).1 $$ Hnew
    with ⟨Hnew1, Hnew2, _⟩
  wp_apply +noauto wp_slice_copy _ _ sl2 vs' dq $$ [Hnew2 Hs2] with %n'' ⟨%Hn'', Hnew2, Hs2⟩
  · iframe Hnew2 Hs2
  have hN : sint.nat (sl.len + sl2.len) = vs.length + vs'.length := by word
  have ha : (vs.take (List.replicate (sint.nat (sl.len + sl2.len)) (zero_val V)).length ++
      (List.replicate (sint.nat (sl.len + sl2.len)) (zero_val V)).drop vs.length).take
        (sint.nat sl.len) = vs := by
    rw [List.length_replicate, List.take_of_length_le (l := vs) (i := sint.nat (sl.len + sl2.len)) (by omega),
      show sint.nat sl.len = vs.length from Hlen.1.symm, List.take_left]
  have hb : (subslice (sint.nat sl.len) (sint.nat (sl.len + sl2.len))
      (vs.take (List.replicate (sint.nat (sl.len + sl2.len)) (zero_val V)).length ++
        (List.replicate (sint.nat (sl.len + sl2.len)) (zero_val V)).drop vs.length)).length =
      vs'.length := by
    simp only [subslice, List.length_drop, List.length_take, List.length_append,
      List.length_replicate]
    omega
  rw [ha, hb, List.take_length, List.drop_of_length_le (i := vs'.length) (by omega),
    List.append_nil]
  have hnl : nsl.len = sl.len + sl2.len := by word
  have hs : slice.slice nsl V (W64 0) (sl.len + sl2.len) = nsl := by
    rw [← hnl]; exact (slice_slice_trivial nsl).symm
  ihave H := ownSlice_combine sl.len nsl _ vs vs' (W64 0) (sl.len + sl2.len)
    ⟨by word, by word, by word, by word⟩ $$ Hnew1 Hnew2
  rw [hs]
  isplitl []
  · ipureintro; exact isPanic_intoVal _
  imodintro
  iapply HΦ
  iframe Hs2 Hnew_cap H
  iframe Hs Hcap

/-- **`append(sl, sl2)`, keeping `sl`** (`wp_slice_append_undo` with `sliceKeep`): in
place, the result is `sl[0:len(sl)+len(sl2)]`; else `sl` and its capacity come back unchanged. -/
theorem wp_slice_append_keep {st t : go.GoType} [st ↓u go.SliceType t]
    [IntoValTyped (GF := GF) V t]
    (sl : GoSlice) (vs : List V) (sl2 : GoSlice) (vs' : List V) (dq : DFrac) :
    {{ (sl ↦* vs ∗ ownSliceCap V sl (DFrac.own 1) ∗ sl2 ↦*{dq} vs' : IProp GF) }}
      (App (App (Val #(functions go.append [st])) (Val #sl)) (Val #sl2)) @ s; E
    {{ (s' : GoSlice), RET #s';
        s' ↦* (vs ++ vs') ∗ ownSliceCap V s' (DFrac.own 1) ∗ sl2 ↦*{dq} vs' ∗
        sliceKeep V sl s' }} := by
  wp_start_folded as ⟨Hs, Hcap, Hs2⟩
  ihave %Hlen := ownSlice_len _ _ _ $$ Hs
  ihave %Hlen2 := ownSlice_len _ _ _ $$ Hs2
  ihave %Hwf1 := ownSlice_wf _ _ _ $$ Hs
  by_cases hfit : sint.Z sl.len + sint.Z sl2.len ≤ sint.Z sl.cap
  · iapply wp_slice_append_fits sl sl2 _ ⟨Hlen.2, Hlen2.2⟩ hfit
    icases ownSliceCap_split (V := V) (sl.len + sl2.len) sl $$ [Hcap] with ⟨%vs'', Hs_new, Hcap⟩
    · iframe Hcap; ipureintro; constructor <;> word
    ihave %Hlen3 := ownSlice_len _ _ _ $$ Hs_new
    wp_apply +noauto wp_slice_copy _ _ sl2 vs' dq $$ [Hs_new Hs2] with %n ⟨%Hn, Hs_new, Hs2⟩
    · iframe Hs_new Hs2
    have hd : vs''.length = vs'.length := by
      rw [Hlen3.1]; simp only [slice.slice]; word
    rw [hd, List.take_length, List.drop_of_length_le (l := vs'') (i := vs'.length) (by omega),
      List.append_nil]
    isplitl []
    · ipureintro; exact isPanic_intoVal _
    imodintro
    iapply HΦ
    iframe Hs2
    isplitl [Hs Hs_new]
    · iapply ownSlice_combine sl.len sl _ vs vs' (W64 0) (sl.len + sl2.len)
        ⟨by word, by word, by word, by word⟩ $$ [Hs] Hs_new
      iapply (ownSlice_trivial_slice sl _ vs).1 $$ Hs
    isplitl [Hcap]
    · iapply ownSliceCap_slice_change_first sl sl.len (W64 0) (sl.len + sl2.len) _
        ⟨by word, by word, by word, by word, by word⟩ $$ Hcap
    · unfold sliceKeep
      ileft
      ipureintro
      exact ⟨sl.len + sl2.len, rfl, by word, by word⟩
  · wp_apply wp_slice_append_realloc sl vs sl2 vs' dq (by omega) $$ [Hs Hcap Hs2]
      with %nsl ⟨Hnew, Hnew_cap, Hs2, Hs, Hcap⟩
    · iframe
    ihave %Hsl_len := ownSlice_len _ _ _ $$ Hnew
    rw [List.length_append] at Hsl_len
    iapply HΦ
    iframe Hs2 Hnew_cap Hnew
    unfold sliceKeep
    iright
    isplitr
    · ipureintro
      constructor <;> word
    iexists vs
    iframe Hs Hcap

theorem wp_slice_append_persistent {st t : go.GoType} [st ↓u go.SliceType t]
    [IntoValTyped (GF := GF) V t]
    (sl : GoSlice) (vs : List V) (sl2 : GoSlice) (vs' : List V) (dq : DFrac) :
    {{ (sl ↦*□ vs ∗ ownSliceCap V sl (DFrac.own 1) ∗ sl2 ↦*{dq} vs' : IProp GF) }}
      (App (App (Val #(functions go.append [st])) (Val #sl)) (Val #sl2)) @ s; E
    {{ (s' : GoSlice), RET #s';
        s' ↦*□ (vs ++ vs') ∗ ownSliceCap V s' (DFrac.own 1) ∗ sl2 ↦*{dq} vs' }} := by
  iintro %Φ ⟨Hs, Hcap, Hs2⟩ HΦ
  iapply wp_slice_append_dfrac sl vs DFrac.discard sl2 vs' dq $$ [Hs Hcap Hs2] HΦ
  iframe Hs Hcap Hs2
  ipureintro; exact DFrac.valid_discard


/-- What `copy(s[i:k], s[j:n])` (`n = len(s)`, `k = i + (n - j)`) leaves in `s`, cut to
`k`: `s` without its elements `[i, j)`. -/
theorem subslice_delete_range_eq {A : Type} (vs : List A) (i j k : Nat) (hij : i ≤ j)
    (hj : j ≤ vs.length) (hk : k = i + (vs.length - j)) :
    subslice 0 k (vs.take i ++
      ((subslice j vs.length vs).take (k - i) ++ (subslice i k vs).drop (vs.length - j)) ++
      vs.drop k) = vs.take i ++ vs.drop j := by
  subst hk
  have h1 : (subslice j vs.length vs).take (i + (vs.length - j) - i) = vs.drop j := by
    simp only [subslice, List.take_length]
    apply List.take_of_length_le
    simp
  have h2 : (subslice i (i + (vs.length - j)) vs).drop (vs.length - j) = [] := by
    simp only [subslice]
    apply List.drop_of_length_le
    simp; omega
  rw [h1, h2, List.append_nil]
  simp only [subslice, List.drop_zero]
  rw [List.take_append_of_le_length (by simp; omega), List.take_of_length_le (by simp; omega)]

/-- `append(s[:i], s[j:]...)`, Go's in-place deletion of the elements `[i, j)` of a
slice: the slice without them, with the capacity. The result always fits, and the
source lies in the capacity of `s[:i]` that it is copied into, so this is
`wp_slice_append_fits` with `wp_slice_copy_within`, not `wp_slice_append`. -/
theorem wp_slice_delete_range {st t : go.GoType} [st ↓u go.SliceType t]
    [IntoValTyped (GF := GF) V t] (sl : GoSlice) (vs : List V) (i j : w64)
    (hij : 0 ≤ sint.Z i ∧ sint.Z i ≤ sint.Z j ∧ sint.Z j ≤ sint.Z sl.len) :
    {{ (sl ↦* vs ∗ ownSliceCap V sl (DFrac.own 1) : IProp GF) }}
      (App (App (Val #(functions go.append [st])) (Val #(slice.slice sl V (W64 0) i)))
        (Val #(slice.slice sl V j sl.len))) @ s; E
    {{ (s' : GoSlice), RET #s';
        s' ↦* (vs.take (sint.nat i) ++ vs.drop (sint.nat j)) ∗
        ownSliceCap V s' (DFrac.own 1) }} := by
  wp_start_folded as ⟨Hs, Hcap⟩
  ihave %Hlen := ownSlice_len _ _ _ $$ Hs
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hs
  have hl1 : (slice.slice sl V (W64 0) i).len = i := by simp only [slice.slice]; word
  have hl2 : (slice.slice sl V j sl.len).len = sl.len - j := by simp only [slice.slice]
  have hc1 : (slice.slice sl V (W64 0) i).cap = sl.cap := by simp only [slice.slice]; word
  iapply wp_slice_append_fits (slice.slice sl V (W64 0) i) (slice.slice sl V j sl.len) _
    (by rw [hl1, hl2]; constructor <;> word) (by rw [hl1, hl2, hc1]; word)
  rw [hl1, hl2, slice_slice sl (W64 0) i i (i + (sl.len - j)) (by word),
    slice_slice sl (W64 0) i (W64 0) (i + (sl.len - j)) (by word)]
  have h0 : ∀ x : w64, W64 0 + x = x := fun x => by word
  simp only [h0]
  wp_apply (wp_slice_copy_within sl vs i (i + (sl.len - j)) j sl.len
    ⟨hij.1, by word, by word⟩ ⟨by word, hij.2.2, by word⟩) $$ [$Hs] as %n ⟨%Hn, Hs⟩
  isplitl []
  · ipureintro; exact isPanic_intoVal _
  ihave ⟨-, Hs, Hcap⟩ := ownSlice_slice_with_cap (W64 0) (i + (sl.len - j)) sl _
    ⟨by word, by word, by word⟩ $$ [$Hs $Hcap]
  imodintro
  iapply HΦ
  iframe Hcap
  iExactEq Hs
  rw [← Hlen.1, show sint.nat (W64 0) = 0 from rfl,
    subslice_delete_range_eq vs (sint.nat i) (sint.nat j) _ (by word) (by word) (by word)]

/-- `append(s[:i], s[i+1:]...)`, Go's in-place deletion of the `i`th element of a
slice (`wp_slice_delete_range`). -/
theorem wp_slice_delete {st t : go.GoType} [st ↓u go.SliceType t]
    [IntoValTyped (GF := GF) V t] (sl : GoSlice) (vs : List V) (i : w64)
    (hi : 0 ≤ sint.Z i ∧ sint.Z i < sint.Z sl.len) :
    {{ (sl ↦* vs ∗ ownSliceCap V sl (DFrac.own 1) : IProp GF) }}
      (App (App (Val #(functions go.append [st])) (Val #(slice.slice sl V (W64 0) i)))
        (Val #(slice.slice sl V (i + W64 1) sl.len))) @ s; E
    {{ (s' : GoSlice), RET #s';
        s' ↦* vs.eraseIdx (sint.nat i) ∗ ownSliceCap V s' (DFrac.own 1) }} := by
  rw [List.eraseIdx_eq_take_drop_succ, show sint.nat i + 1 = sint.nat (i + W64 1) by word]
  exact wp_slice_delete_range sl vs i (i + W64 1) ⟨hi.1, by word, by word⟩

set_option goose.wp.unfoldSliceLiterals true in
/-- **A slice literal**, with its pointer non-null: the literal allocates its backing array, so even
an empty literal (`[]T{}`) is not `nil`, as in Go (a zero-length allocation still yields a valid,
non-nil pointer). `wp_slice_literal` is this without the pointer's fact. -/
theorem wp_slice_literal_nonnull {st t : go.GoType} [IntoValTyped (GF := GF) V t] [st ↓u go.SliceType t]
    (l : List V) (kvs : List keyed_element) (Φ : val → IProp GF) :
    WP (App (Val (GoInstruction (CompositeLiteral (go.ArrayType (go.arrayLiteralSize kvs) t))))
          (Val (LiteralValueV kvs))) @ s; E
      {{ v, ⌜v = #(array.mk (go.arrayLiteralSize kvs) l)⌝ ∗
        (∀ sl_ptr : Loc, ⌜sl_ptr ≠ null⌝ -∗
          (slice.mk sl_ptr (W64 (go.arrayLiteralSize kvs)) (W64 (go.arrayLiteralSize kvs)) ↦* l ∗
            ownSliceCap V (slice.mk sl_ptr (W64 (go.arrayLiteralSize kvs))
              (W64 (go.arrayLiteralSize kvs))) (DFrac.own 1)) -∗
          Φ #(slice.mk sl_ptr (W64 (go.arrayLiteralSize kvs)) (W64 (go.arrayLiteralSize kvs)))) }} ⊢
    WP (App (Val (GoInstruction (CompositeLiteral st))) (Val (LiteralValueV kvs))) @ s; E {{ Φ }} := by
  iintro HΦ
  wp_pures
  by_cases hlen : go.arrayLiteralSize kvs < 2 ^ 63
  · rw [ite_eq_left hlen]
    wp_pures
    wp_alloc_auto
    wp_pure
    wp_pure
    wp_bind (App (Val (GoInstruction (CompositeLiteral (go.ArrayType _ t)))) (Val (LiteralValueV kvs)))
    wp_apply_core wp_wand $$ HΦ
    iintro %v ⟨%Hv, HΦ⟩
    subst Hv
    wp_auto
    have h0 : 0 ≤ go.arrayLiteralSize kvs := by
      unfold go.arrayLiteralSize; split; omega
    rw [ite_eq_left ⟨by decide, by word, by word⟩]
    have hz : W64 (go.arrayLiteralSize kvs) - W64 0 = W64 (go.arrayLiteralSize kvs) := by word
    simp only [show sint.Z (W64 0) = 0 from rfl, go.arrayIndexRef_0, hz]
    wp_pures
    ihave %Hlen := array_len _ _ _ _ $$ tmp
    ihave %Hnn := typedPointsto_not_null _ _ _ $$ tmp
    iapply HΦ $$ %tmp_ptr %Hnn
    isplitl [tmp]
    · iapply slice_array tmp_ptr _ (array.mk (go.arrayLiteralSize kvs) l) (by simp only; omega)
      iexact tmp
    · iapply ownSliceCap_empty _ rfl (by simp only; word)
  · rw [ite_eq_right hlen]; iapply wp_AngelicExit

/-- **A slice literal** (`wp_slice_literal_nonnull` without the pointer's fact). -/
theorem wp_slice_literal {st t : go.GoType} [IntoValTyped (GF := GF) V t] [st ↓u go.SliceType t]
    (l : List V) (kvs : List keyed_element) (Φ : val → IProp GF) :
    WP (App (Val (GoInstruction (CompositeLiteral (go.ArrayType (go.arrayLiteralSize kvs) t))))
          (Val (LiteralValueV kvs))) @ s; E
      {{ v, ⌜v = #(array.mk (go.arrayLiteralSize kvs) l)⌝ ∗
        (∀ sl_ptr : Loc,
          (slice.mk sl_ptr (W64 (go.arrayLiteralSize kvs)) (W64 (go.arrayLiteralSize kvs)) ↦* l ∗
            ownSliceCap V (slice.mk sl_ptr (W64 (go.arrayLiteralSize kvs))
              (W64 (go.arrayLiteralSize kvs))) (DFrac.own 1)) -∗
          Φ #(slice.mk sl_ptr (W64 (go.arrayLiteralSize kvs)) (W64 (go.arrayLiteralSize kvs)))) }} ⊢
    WP (App (Val (GoInstruction (CompositeLiteral st))) (Val (LiteralValueV kvs))) @ s; E {{ Φ }} := by
  iintro HΦ
  iapply wp_slice_literal_nonnull l kvs Φ
  iapply wp_wand $$ HΦ
  iintro %v ⟨%Hv, HΦ⟩
  isplitr
  · ipureintro; exact Hv
  iintro %sl_ptr %_ Hs
  iapply HΦ $$ Hs

theorem wp_unsafe_slice_data {t : go.GoType} [TypeRepr t V] (sl : GoSlice) :
    {{ (True : IProp GF) }}
      (App (Val #(functions «unsafe».SliceData [t])) (Val #sl)) @ s; E
    {{ (p : Loc), RET #p;
      ⌜(0 < sint.Z sl.cap → p = sl.ptr) ∧
       (sint.Z sl.cap ≤ 0 ∧ sl = slice.nil → p = null) ∧
       (sint.Z sl.cap ≤ 0 ∧ sl ≠ slice.nil → p ≠ null)⌝ }} := by
  rw [func_unfold]
  iintro %Φ _ HΦ
  wp_pures
  by_cases hcap : 0 < sint.Z sl.cap
  · have hlt : sint.Z (W64 0) < sint.Z sl.cap := by simpa using hcap
    have hd : decide (sint.Z (W64 0) < sint.Z sl.cap) = true := decide_eq_true hlt
    rw [hd]
    have hsl : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z (W64 1) ∧
        sint.Z (W64 1) ≤ sint.Z sl.cap := by
      simp only [show sint.Z (W64 0) = 0 from rfl, show sint.Z (W64 1) = 1 from rfl]
      omega
    wp_pures
    rw [ite_eq_left hsl]
    simp only [slice.slice, show W64 1 - W64 0 = W64 1 from rfl,
      show sl.cap - W64 0 = sl.cap from by word,
      show sint.Z (W64 0) = 0 from rfl]
    wp_pures
    simp only [sliceIndexRef, show sint.Z (W64 0) = 0 from rfl, go.arrayIndexRef_0]
    iapply HΦ $$ %sl.ptr
    ipureintro
    refine ⟨fun _ => rfl, fun h => absurd hcap (by omega), fun h => absurd hcap (by omega)⟩
  · have hle : ¬ sint.Z (W64 0) < sint.Z sl.cap := by simpa using hcap
    have hd : decide (sint.Z (W64 0) < sint.Z sl.cap) = false := decide_eq_false hle
    rw [hd]
    wp_pures
    by_cases hnil : sl = slice.nil
    · have hdn : decide (sl = slice.nil) = true := _root_.decide_eq_true hnil
      rw [hnil, show decide (slice.nil = slice.nil) = true from rfl]
      wp_pures
      iapply HΦ $$ %null
      ipureintro
      exact ⟨fun h => absurd (hnil ▸ h) hcap, fun _ => rfl, fun h => absurd rfl h.2⟩
    · have hdn : decide (sl = slice.nil) = false := decide_eq_false hnil
      rw [hdn]
      wp_pures
      wp_apply wp_GoPrealloc as %p %hnn
      iapply HΦ $$ %p
      ipureintro
      exact ⟨fun h => absurd h (by omega), fun h => absurd h.2 hnil, fun _ => hnn⟩

end wps

end Perennial
