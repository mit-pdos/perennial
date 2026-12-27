/-
What the proof of `Sort` uses about its entries: a permutation of the sorted `KeyValue`s is one of
the entries; the entries' keys can be made read-only for good, as `compare` reads them in the
comparisons of the sort; and the key of a `KeyValue` (`keyOf`), by which the sort orders every
`KeyValue`.
-/
module

public import Perennial.Proof.internal.fmtsort.Order
public import Perennial.Proof.slices.SortBasics
public import Perennial.Proof.reflect.HoldsLemmas

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace internal.fmtsort

theorem perm_of_map {α β : Type} (f : α → β) {l' m : List β} (h : l' ≡ₚ m) :
    ∀ l : List α, l.map f = l' → ∃ l₂, l ≡ₚ l₂ ∧ l₂.map f = m := by
  induction h with
  | nil => intro l hl; exact ⟨l, .refl _, hl⟩
  | cons x _ ih =>
    intro l hl
    obtain ⟨a, l', rfl, rfl, hl'⟩ := List.map_eq_cons_iff.1 hl
    obtain ⟨l₂, hp, hm⟩ := ih l' hl'
    exact ⟨a :: l₂, hp.cons a, by simp [hm]⟩
  | swap x y t =>
    intro l hl
    obtain ⟨a, l', rfl, rfl, hl'⟩ := List.map_eq_cons_iff.1 hl
    obtain ⟨b, l'', rfl, rfl, rfl⟩ := List.map_eq_cons_iff.1 hl'
    exact ⟨b :: a :: l'', .swap b a l'', rfl⟩
  | trans _ _ ih1 ih2 =>
    intro l hl
    obtain ⟨l₁, hp1, hm1⟩ := ih1 l hl
    obtain ⟨l₂, hp2, hm2⟩ := ih2 l₁ hm1
    exact ⟨l₂, hp1.trans hp2, hm2⟩

theorem isEntries_perm {K V H : Type} [DecidableEq K] {es es' : List (reflect.MapEntry K V H)}
    {E : GMap K V} (hp : es ≡ₚ es') (h : reflect.isEntries es E) : reflect.isEntries es' E :=
  ⟨(hp.map _).nodup_iff.1 h.1, fun k x => by simp only [← h.2 k x, hp.mem_iff]⟩

theorem isEntries_length {K V H : Type} [DecidableEq K] {es : List (reflect.MapEntry K V H)}
    {E : GMap K V} (h : reflect.isEntries es E) : es.length = GMap.size E := by
  rw [GMap.size_eq_length E (es.map (·.key)) h.1 (fun k => ?_), List.length_map]
  rw [Option.isSome_iff_exists, List.mem_map]
  constructor
  · rintro ⟨e, he, rfl⟩
    exact ⟨e.elem, (h.2 _ _).1 ⟨e, he, rfl, rfl⟩⟩
  · rintro ⟨x, hx⟩
    obtain ⟨e, he, hk, -⟩ := (h.2 k x).2 hx
    exact ⟨e, he, hk⟩

/-- An order on the keys is one on what has keys. -/
theorem strictWeakOrder_comap {A B : Type} (f : A → B) {R : B → B → Prop}
    (h : slices.StrictWeakOrder R) : slices.StrictWeakOrder (fun x y => R (f x) (f y)) where
  strict_weak_order_irrefl x := h.strict_weak_order_irrefl (f x)
  strict_weak_order_trans x y z := h.strict_weak_order_trans (f x) (f y) (f z)
  strict_weak_order_equiv :=
    ⟨fun x => h.strict_weak_order_equiv.refl (f x), fun h' => h.strict_weak_order_equiv.symm h',
      fun h1 h2 => h.strict_weak_order_equiv.trans h1 h2⟩

section keys
variable [GooseExts] {K V : Type} [ZeroVal K]

/-- The `KeyValue` of an entry. -/
abbrev entryKV (e : reflect.MapEntry K V reflect.Value) : KeyValue := KeyValue.mk e.keyH e.elemH

open Classical in
/-- The key of the entry of `es` whose `KeyValue` is `kv`; of another `KeyValue`, the zero key. -/
def keyOf (es : List (reflect.MapEntry K V reflect.Value)) (kv : KeyValue) : K :=
  if h : ∃ e ∈ es, entryKV e = kv then h.choose.key else zero_val K

theorem keyOf_spec {es : List (reflect.MapEntry K V reflect.Value)} {kv : KeyValue}
    (h : ∃ e ∈ es, entryKV e = kv) : ∃ e ∈ es, entryKV e = kv ∧ keyOf es kv = e.key := by
  refine ⟨h.choose, h.choose_spec.1, h.choose_spec.2, ?_⟩
  unfold keyOf
  rw [dite_eq_left h]

theorem keyOf_entry {es : List (reflect.MapEntry K V reflect.Value)}
    (hinj : ∀ e ∈ es, ∀ e' ∈ es, e.keyH = e'.keyH → e.key = e'.key)
    {e : reflect.MapEntry K V reflect.Value} (he : e ∈ es) : keyOf es (entryKV e) = e.key := by
  obtain ⟨e', he', hkv, hk⟩ := keyOf_spec ⟨e, he, rfl⟩
  rw [hk]
  exact hinj e' he' e he (congrArg KeyValue.Key' hkv)

end keys

section entries
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable {K V : Type} [ZeroVal K] [ZeroVal V]
variable [TypedPointsto (GF := GF) K] [TypedPointsto (GF := GF) V]

/-- The keys of the entries, read-only for good. -/
def keysHeld (Kt : go.GoType) (es : List (reflect.MapEntry K V reflect.Value)) : IProp GF :=
  iprop([∗list] e ∈ es, e.keyH.holds Kt DFrac.discard e.key)

instance keysHeld_persistent (Kt : go.GoType) (es : List (reflect.MapEntry K V reflect.Value)) :
    Persistent (keysHeld (GF := GF) Kt es) := by
  unfold keysHeld; infer_instance

theorem keysHeld_mem {Kt : go.GoType} {es : List (reflect.MapEntry K V reflect.Value)}
    {e : reflect.MapEntry K V reflect.Value} (he : e ∈ es) :
    keysHeld (GF := GF) Kt es ⊢ e.keyH.holds Kt DFrac.discard e.key := by
  unfold keysHeld
  exact BigSepL.bigSepL_mem (Φ := fun e : reflect.MapEntry K V reflect.Value =>
    e.keyH.holds (GF := GF) Kt DFrac.discard e.key) he

/-- The entries' keys, made read-only for good. -/
theorem entries_persist (Kt Vt : go.GoType) (f : w64) (dqk dqv : DFrac)
    (es : List (reflect.MapEntry K V reflect.Value)) :
    ([∗list] e ∈ es, reflect.ownMapEntry (GF := GF) Kt Vt f dqk dqv e) ⊢
      |==> (([∗list] e ∈ es, reflect.ownMapEntry Kt Vt f DFrac.discard dqv e) ∗
        keysHeld Kt es) := by
  induction es with
  | nil =>
    iintro _
    imodintro
    unfold keysHeld
    isplitl []
    · iapply BigSepL.bigSepL_nil.2; itrivial
    · iapply BigSepL.bigSepL_nil.2; itrivial
  | cons e es ih =>
    iintro H
    icases BigSepL.bigSepL_cons.1 $$ H with ⟨He, H⟩
    imod ih $$ H with ⟨H, Hk⟩
    unfold reflect.ownMapEntry
    icases He with ⟨Hek, Hev, %hf⟩
    imod reflect.Value.holds_persist _ _ _ _ $$ Hek with #Hek
    imodintro
    isplitl [H Hev]
    · iapply BigSepL.bigSepL_cons.2
      iframe H Hev
      iframe #
      ipureintro; exact hf
    · unfold keysHeld
      iapply BigSepL.bigSepL_cons.2
      iframe Hk
      iexact Hek

/-- Entries of one key `Value` have one key. -/
theorem keysHeld_inj [go.IntoValInj K] (Kt : go.GoType)
    (es : List (reflect.MapEntry K V reflect.Value)) :
    keysHeld (GF := GF) Kt es ⊢
      ⌜∀ e ∈ es, ∀ e' ∈ es, e.keyH = e'.keyH → e.key = e'.key⌝ := by
  have h : ∀ p : {p : reflect.MapEntry K V reflect.Value × reflect.MapEntry K V reflect.Value //
      p.1 ∈ es ∧ p.2 ∈ es ∧ p.1.keyH = p.2.keyH},
      keysHeld (GF := GF) Kt es ⊢ ⌜p.1.1.key = p.1.2.key⌝ := by
    rintro ⟨⟨e, e'⟩, he, he', hh⟩
    iintro #H
    ihave #H1 := keysHeld_mem he $$ H
    ihave #H2 := keysHeld_mem he' $$ H
    dsimp only at hh ⊢
    rw [hh]
    iapply reflect.Value.holds_agree $$ H1 H2
  refine ((forall_intro h).trans pure_forall.2).trans (pure_mono fun H e he e' he' hh => ?_)
  exact H ⟨⟨e, e'⟩, he, he', hh⟩

end entries

end internal.fmtsort

end Perennial
