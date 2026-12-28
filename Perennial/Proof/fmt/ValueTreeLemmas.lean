/-
Lemmas on the vocabulary of `ValueTree.lean`: what `HoldsTree` says of a type; the read-only bits of
the parts of a value; the order of a map's keys; and the text of a list grown by one.
-/
module

public import Perennial.Proof.fmt.ValueTree
public import Perennial.Proof.reflect.DirectIface
public import Perennial.Spec.internal.fmtsort.compare
public import Perennial.Proof.internal.fmtsort.Order

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

/-! ## Flags -/

namespace reflect

theorem flagRo_and (f : w64) : flagRo f &&& W64 96 = flagRo f := by
  unfold flagRo; split <;> decide

/-- `flagRo` depends on the read-only bits alone. -/
theorem flagRo_bits (f : w64) : flagRo (f &&& W64 96) = flagRo f := by
  unfold flagRo
  rw [BitVec.and_assoc, show (W64 96 &&& W64 96 : w64) = W64 96 by decide]

theorem and_352_96 {f g : w64} (h : f &&& W64 352 = flagRo g) : f &&& W64 96 = flagRo g := by
  rw [← flagRo_and g, ← h, BitVec.and_assoc, show (W64 352 &&& W64 96 : w64) = W64 96 by decide]

/-- The flag of what `Elem` returns for an interface of flag `f`: the kind, and the bits. -/
theorem elemFlag_ro (k : Nat) (hk : k < 27) (f : w64) :
    (W64 k ||| flagRo f) &&& W64 31 = W64 k ∧ (W64 k ||| flagRo f) &&& W64 512 = W64 0 ∧
    (W64 k ||| flagRo f) &&& W64 128 = W64 0 ∧ (W64 k ||| flagRo f) &&& W64 96 = flagRo f ∧
    (W64 k ||| W64 128 ||| flagRo f) &&& W64 31 = W64 k ∧
    (W64 k ||| W64 128 ||| flagRo f) &&& W64 512 = W64 0 ∧
    (W64 k ||| W64 128 ||| flagRo f) &&& W64 128 ≠ W64 0 ∧
    (W64 k ||| W64 128 ||| flagRo f) &&& W64 96 = flagRo f := by
  unfold flagRo
  split <;> (revert k; decide)

section holds
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V]

/-- An indirect `Value` of the variable `q` holds what `q` does. -/
theorem Value.holds_var {v : Value} {T : go.GoType} {k : Nat} {q : Loc} {dq : DFrac} {x : V}
    (htyp : v.typ_' = go.tok T) (hkind : go.kindOf (_root_.Perennial.underlying T) = some k)
    (hk : v.flag' &&& W64 31 = W64 k) (hm : v.flag' &&& W64 512 = W64 0)
    (h128 : v.flag' &&& W64 128 ≠ W64 0) (hptr : v.ptr' = interface.mkOk (go.PointerType T) #q) :
    (q ↦{dq} x : IProp GF) ⊢ v.holds T dq x ∗ (v.holds T dq x -∗ q ↦{dq} x) := by
  unfold Value.holds
  iintro Hq
  isplitl [Hq]
  · isplitr
    · ipureintro; exact ⟨htyp, ⟨k, hkind, hk⟩, hm⟩
    iright
    iexists q
    iframe Hq
    ipureintro
    exact ⟨h128, hptr⟩
  iintro ⟨-, H⟩
  icases H with (%hdir | ⟨%q', %hq', Hq⟩)
  · exact (h128 hdir.2.1).elim
  · have h := hptr.symm.trans hq'.2
    simp only [interface.mkOk, GoInterface.ok.injEq, GoInterfaceOk.mk.injEq, true_and] at h
    obtain rfl := go.intoVal_inj h
    iexact Hq

end holds

end reflect

namespace fmt

theorem fieldFlag_ro (f : w64) (fd : go.field_decl) (ex : Bool) (k : Nat) (hk : k < 27) :
    reflect.fieldFlag f fd ex k &&& W64 96 = fieldRo (f &&& W64 96) fd ex := by
  have hb : ∀ k : Nat, k < 27 → W64 k &&& W64 96 = W64 0 := by decide
  unfold reflect.fieldFlag fieldRo
  rw [reflect.and_or_or_and, hb k hk, BitVec.and_assoc,
    show (W64 416 &&& W64 96 : w64) = W64 32 by decide,
    show (W64 96 &&& W64 32 : w64) = W64 32 by decide, show ∀ x : w64, x ||| W64 0 = x from fun x => BitVec.or_zero]
  congr 1
  cases ex <;> cases go.isEmbeddedField fd <;> decide

/-! ## Texts -/

theorem spaced_concat (xs : List GoString) (x : GoString) :
    spaced (xs ++ [x]) = spaced xs ++ ((if xs = [] then [] else [W8 32]) ++ x) := by
  match xs with
  | [] => rfl
  | [y] => simp [spaced]
  | y :: z :: xs =>
    have ih := spaced_concat (z :: xs) x
    simp only [List.cons_append, spaced] at ih ⊢
    rw [ih]
    simp

/-- The text of the first `n + 1` strings, from that of the first `n`. -/
theorem spaced_take_succ (xs : List GoString) (n : Nat) (x : GoString) (h : xs[n]? = some x) :
    spaced (xs.take (n + 1)) =
      spaced (xs.take n) ++ ((if n = 0 then [] else [W8 32]) ++ x) := by
  have hn : n < xs.length := (List.getElem?_eq_some_iff.1 h).1
  rw [List.take_add_one, h, Option.toList_some, spaced_concat]
  congr 2
  have : (xs.take n = []) ↔ n = 0 := by
    rw [List.take_eq_nil_iff]
    constructor
    · rintro (h | rfl)
      · exact h
      · simp at hn
    · exact Or.inl
  simp only [this]

/-! ## Types -/

section types
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

theorem kindOf_string : go.kindOf go.string = some 24 := by
  simp [go.kindOf, go.bool, go.int, go.int8, go.int16, go.int32, go.int64,
    go.uint, go.uint8, go.uint16, go.uint32, go.uint64, go.uintptr,
    go.float32, go.float64, go.complex64, go.complex128, go.string]

theorem kindOf_bool : go.kindOf go.bool = some 1 := by
  simp [go.kindOf, go.bool]

variable {ro : w64} {T : go.GoType} {X : GoVal (GF := GF) T} {t : Tree} {R : IProp GF}

theorem HoldsTree.notLayoutModelled (h : HoldsTree ro T X t R) : go.NotLayoutModelled T := by
  cases h <;> first | infer_instance | exact ⟨rfl⟩ | exact ⟨reflect.notLayoutModelled_of_directIfaceN ‹_›⟩

theorem HoldsTree.kind (h : HoldsTree ro T X t R) :
    ∃ k, go.kindOf (_root_.Perennial.underlying T) = some k := by
  have hu : ∀ {u : go.GoType} [T ↓u u], _root_.Perennial.underlying T = u := go.is_underlying
  cases h with
  | bool => exact ⟨_, by rw [hu]; exact kindOf_bool⟩
  | str => exact ⟨_, by rw [hu]; exact kindOf_string⟩
  | int k _ _ hk | uint k _ _ hk => exact ⟨k, by rw [hu]; exact hk⟩
  | meth _ _ _ k _ _ hk => exact ⟨k, hk⟩
  | nil | iface | struct | slice | ptr | map => exact ⟨_, by rw [hu]; rfl⟩

/-- `t` is a value printed by its own method, or an interface that holds one: `printValue` calls the
method where the value may be read out (below the top). -/
def Tree.isMeth : Tree → Bool
  | .meth _ => true
  | .iface t => t.isMeth
  | _ => false

theorem flagRo_eq_zero {f : w64} (h : reflect.flagRo f = W64 0) : f &&& W64 96 = W64 0 := by
  unfold reflect.flagRo at h
  split at h
  · assumption
  · exact absurd h (by decide)

theorem HoldsTree.meth_inv {s : GoString} (h : HoldsTree ro T X (.meth s) R) :
    ro = W64 0 ∧ ∃ (m : GoString) (n : Nat) (d : Bool),
      go.isInterfaceType (_root_.Perennial.underlying T) = false ∧
      reflect.directIfaceN n T = some d ∧ MethodArg ⟨T, #X.x⟩ m ∧
      R = methodSpec ⟨T, #X.x⟩ m (· = s) := by
  cases h with
  | meth _ m _ k n d hk h20 hd hm =>
    haveI : T ↓u _root_.Perennial.underlying T := ⟨rfl⟩
    exact ⟨rfl, m, n, d, (reflect.not_interface_of_kind hk h20).1, hd, hm, rfl⟩

/-- `fmt` calls no method of a value that is not an interface and not printed by its method. -/
theorem HoldsTree.quiet (h : HoldsTree ro T X t R)
    (hi : go.isInterfaceType (_root_.Perennial.underlying T) = false) (hm : t.isMeth = false) :
    Quiet ro T := by
  have hu : ∀ {u : go.GoType} [T ↓u u], _root_.Perennial.underlying T = u := go.is_underlying
  cases h with
  | nil | iface => rw [hu] at hi; cases hi
  | meth => cases hm
  | slice | ptr => exact fun _ => by assumption
  | _ => assumption

/-- Whether an interface stores a value that is not an interface in its data word is known. -/
theorem HoldsTree.direct (h : HoldsTree ro T X t R)
    (hi : go.isInterfaceType (_root_.Perennial.underlying T) = false) :
    ∃ n d, reflect.directIfaceN n T = some d := by
  have hu : ∀ {u : go.GoType} [T ↓u u], _root_.Perennial.underlying T = u := go.is_underlying
  cases h with
  | nil | iface => rw [hu] at hi; cases hi
  | bool => exact ⟨1, _, reflect.directIfaceN_of_kind 0 kindOf_bool (by omega) (by omega)⟩
  | str => exact ⟨1, _, reflect.directIfaceN_of_kind 0 kindOf_string (by omega) (by omega)⟩
  | int k _ _ hk | uint k _ _ hk =>
    exact ⟨1, _, reflect.directIfaceN_of_kind 0 hk (by omega) (by omega)⟩
  | struct _ n _ _ _ _ hd => exact ⟨n, _, hd⟩
  | meth _ _ _ _ n d _ _ hd => exact ⟨n, d, hd⟩
  | slice => exact ⟨1, _, reflect.directIfaceN_of_kind (k := 23) 0 rfl (by omega) (by omega)⟩
  | ptr =>
    exact ⟨1, _, reflect.directIfaceN_of_kind (u := go.PointerType _) (k := 22) 0 rfl (by omega)
      (by omega)⟩
  | map => exact ⟨1, _, reflect.directIfaceN_of_kind (k := 21) 0 rfl (by omega) (by omega)⟩

/-- An interface that is a printable value is nil or holds one. -/
theorem HoldsTree.iface_cases (h : HoldsTree ro T X t R)
    (hi : go.isInterfaceType (_root_.Perennial.underlying T) = true) :
    (∃ elems, _root_.Perennial.underlying T = go.InterfaceType elems) ∧
    ((t = .nil ∧ (#X.x : val) = #(interface.nil : GoInterface)) ∨
      ∃ (T' : go.GoType) (X' : GoVal (GF := GF) T') (n : Nat) (d : Bool) (t' : Tree),
        t = .iface t' ∧ (#X.x : val) = #(interface.mkOk T' #X'.x) ∧
        go.isInterfaceType (_root_.Perennial.underlying T') = false ∧
        reflect.directIfaceN n T' = some d ∧ HoldsTree (reflect.flagRo ro) T' X' t' R) := by
  have hu : ∀ {u : go.GoType} [T ↓u u], _root_.Perennial.underlying T = u := go.is_underlying
  have hk : ∀ {u : go.GoType} {k : Nat} [T ↓u u], go.kindOf u = some k → k ≠ 20 → False := by
    intro u k _ hk h20
    rw [hu, (reflect.not_interface_of_kind hk h20).1] at hi
    cases hi
  cases h with
  | nil y hy => exact ⟨⟨_, hu⟩, Or.inl ⟨rfl, hy⟩⟩
  | iface y X' t' _ hy hni h' =>
    obtain ⟨n, d, hd⟩ := h'.direct hni
    exact ⟨⟨_, hu⟩, Or.inr ⟨_, X', n, d, t', rfl, hy, hni, hd, h'⟩⟩
  | bool => exact (hk kindOf_bool (by omega)).elim
  | str => exact (hk kindOf_string (by omega)).elim
  | int k _ _ h1 | uint k _ _ h1 => exact (hk h1 (by omega)).elim
  | struct => exact (hk (k := 25) rfl (by omega)).elim
  | meth _ _ _ _ _ _ h1 h2 =>
    haveI : T ↓u _root_.Perennial.underlying T := ⟨rfl⟩
    exact (hk h1 h2).elim
  | slice => exact (hk (k := 23) rfl (by omega)).elim
  | ptr => exact (hk (u := go.PointerType _) (k := 22) rfl (by omega)).elim
  | map => exact (hk (k := 21) rfl (by omega)).elim

theorem HoldsTree.iface_type {t : Tree} (h : HoldsTree ro T X (.iface t) R) :
    go.isInterfaceType (_root_.Perennial.underlying T) = true := by
  cases h with
  | @iface _ _ _ _ _ elems =>
    rw [show _root_.Perennial.underlying T = go.InterfaceType elems from go.is_underlying]; rfl

/-- A tree that is printed by a method: the value has the method, or is an interface holding a value
that has it. Either may be read out. -/
theorem HoldsTree.meth_cases (h : HoldsTree ro T X t R) (hm : t.isMeth = true) :
    ro &&& W64 96 = W64 0 ∧ ∃ m s : GoString,
      ((∃ (n : Nat) (d : Bool), go.isInterfaceType (_root_.Perennial.underlying T) = false ∧
          reflect.directIfaceN n T = some d ∧ MethodArg ⟨T, #X.x⟩ m ∧ t = .meth s ∧
          R = methodSpec ⟨T, #X.x⟩ m (· = s)) ∨
        ∃ (elems : List go.InterfaceElem) (T' : go.GoType) (X' : GoVal (GF := GF) T'),
          _root_.Perennial.underlying T = go.InterfaceType elems ∧
          (#X.x : val) = #(interface.mkOk T' #X'.x) ∧ MethodArg ⟨T', #X'.x⟩ m ∧
          t = .iface (.meth s) ∧ R = methodSpec ⟨T', #X'.x⟩ m (· = s)) := by
  cases t with
  | meth s =>
    obtain ⟨rfl, m, n, d, h1, h2, h3, h4⟩ := h.meth_inv
    exact ⟨by decide, m, s, Or.inl ⟨n, d, h1, h2, h3, rfl, h4⟩⟩
  | iface t =>
    obtain ⟨⟨elems, hu⟩, ⟨h0, -⟩ | ⟨T', X', n, d, t', he, hx, hni, -, h'⟩⟩ :=
      h.iface_cases h.iface_type
    · cases h0
    cases he
    cases t with
    | meth s =>
      obtain ⟨hr, m, _, _, -, -, h3, h4⟩ := h'.meth_inv
      exact ⟨flagRo_eq_zero hr, m, s, Or.inr ⟨elems, T', X', hu, hx, h3, rfl, h4⟩⟩
    | iface t => rw [h'.iface_type] at hni; cases hni
    | _ => cases hm
  | _ => cases hm

theorem fieldRo_sticky {f : w64} (h : f &&& W64 32 ≠ W64 0) (fd : go.field_decl) (ex : Bool) :
    fieldRo f fd ex &&& W64 32 ≠ W64 0 := by
  unfold fieldRo
  intro h'
  rw [BitVec.and_or_distrib_right, BitVec.and_assoc,
    show (W64 32 &&& W64 32 : w64) = W64 32 by decide] at h'
  exact h (BitVec.or_eq_zero_iff.1 h').1

/-- A value under an unexported field (`flagStickyRO`, 32) has no part printed by a method and no
pointer that is followed: any depth will do. -/
theorem HoldsTree.at_of_ro (h : HoldsTree ro T X t R) (hr : ro &&& W64 32 ≠ W64 0) :
    ∀ n, t.At n := by
  have hf : ∀ {f : w64}, f &&& W64 32 ≠ W64 0 → reflect.flagRo f &&& W64 32 ≠ W64 0 := by
    intro f h h'
    unfold reflect.flagRo at h'
    split at h'
    · rename_i h0
      apply h
      rw [show (W64 32 : w64) = W64 96 &&& W64 32 by decide, ← BitVec.and_assoc, h0]
      decide
    · exact absurd h' (by decide)
  induction h with
  | bool | int | uint | str | nil => intro n; simp only [Tree.At]
  | meth | slice | ptr => exact absurd (by decide) hr
  | iface _ _ _ _ _ _ _ ih => intro n; simp only [Tree.At]; exact ih (hf hr) _
  | struct _ _ l _ _ _ _ _ _ _ ih =>
    intro n
    simp only [Tree.At, Tree.AtFields_iff, List.mem_map]
    rintro _ ⟨f, hf, rfl⟩
    exact ih f hf (fieldRo_sticky hr _ _) _
  | map _ _ _ _ _ _ _ l _ _ _ _ _ _ _ _ _ ih1 ih2 =>
    intro n
    simp only [Tree.At, Tree.AtEntries_iff, List.mem_map]
    rintro _ ⟨e, he, rfl⟩
    exact ⟨ih1 e he (hf hr) _, ih2 e he (hf hr) _⟩

theorem Tree.not_ptr_of_at {t : Tree} {n : Nat} {p : Prop} (h : t.At (n + 1)) (h' : t.isPtr = true) :
    p := by
  cases t with
  | ptr t => simp only [Tree.At] at h; omega
  | _ => cases h'

/-- A pointer is of kind `Pointer`. -/
theorem HoldsTree.ptr_kind {k : Nat} (h : HoldsTree ro T X t R) (hp : t.isPtr = true)
    (hk : go.kindOf (_root_.Perennial.underlying T) = some k) : k = 22 := by
  have hu : ∀ {u : go.GoType} [T ↓u u], _root_.Perennial.underlying T = u := go.is_underlying
  cases h with
  | ptr => rw [hu (u := go.PointerType _)] at hk; cases hk; rfl
  | _ => cases hp

/-- What `printValue` follows a pointer to is a slice, a struct or a map. -/
theorem HoldsTree.composite_kind {k : Nat} (h : HoldsTree ro T X t R) (hc : t.isComposite = true)
    (hk : go.kindOf (_root_.Perennial.underlying T) = some k) : k = 21 ∨ k = 23 ∨ k = 25 := by
  have hu : ∀ {u : go.GoType} [T ↓u u], _root_.Perennial.underlying T = u := go.is_underlying
  cases h with
  | struct | slice | map => rw [hu] at hk; cases hk; simp
  | _ => cases hc

/-- What prints a tree at depth `n + 2` prints it at depth `n + 1`. -/
theorem Tree.at_pred : ∀ (t : Tree) (n : Nat), t.At (n + 2) → t.At (n + 1)
  | .meth _, n, h => by simp only [Tree.At] at h ⊢; omega
  | .ptr _, n, h => by simp only [Tree.At] at h; omega
  | .iface t, n, h => by simp only [Tree.At] at h ⊢; exact Tree.at_pred t (n + 1) h
  | .struct fs, n, h => by
    simp only [Tree.At, Tree.AtFields_iff] at h ⊢
    exact fun f hf => Tree.at_pred f.2 (n + 1) (h f hf)
  | .slice ts, n, h => by
    simp only [Tree.At, Tree.AtAll_iff] at h ⊢
    exact fun t ht => Tree.at_pred t (n + 1) (h t ht)
  | .map es, n, h => by
    simp only [Tree.At, Tree.AtEntries_iff] at h ⊢
    exact fun e he => ⟨Tree.at_pred e.1 (n + 1) (h e he).1, Tree.at_pred e.2 (n + 1) (h e he).2⟩
  | .bool _, _, _ | .int _, _, _ | .str _, _, _ | .nil, _, _ => by simp only [Tree.At]
termination_by t => sizeOf t
decreasing_by
  all_goals simp_wf
  · have h1 := List.sizeOf_lt_of_mem hf; have : sizeOf f.2 < sizeOf f := by cases f; simp; omega
    omega
  · have h1 := List.sizeOf_lt_of_mem ht; omega
  · have h1 := List.sizeOf_lt_of_mem he; have : sizeOf e.1 < sizeOf e := by cases e; simp; omega
    omega
  · have h1 := List.sizeOf_lt_of_mem he; have : sizeOf e.2 < sizeOf e := by cases e; simp; omega
    omega

/-! ## The order of the keys -/

section keys
variable {K : Type} [ZeroVal K] [TypedPointsto (GF := GF) K] {Kt : go.GoType} {lt : K → K → Prop}

/-- The order of the keys is a strict total order. -/
theorem KeyOrder.total (h : KeyOrder (GF := GF) Kt lt) :
    (∀ x, ¬ lt x x) ∧ (∀ x y z, lt x y → lt y z → lt x z) ∧
      ∀ x y, ¬ lt x y → ¬ lt y x → x = y := by
  cases h with
  | str =>
    exact ⟨go.goStringLt_irrefl, fun _ _ _ => go.goStringLt_trans,
      fun _ _ => go.goStringLt_eq_of_not_lt⟩
  | bool =>
    refine ⟨fun x h => ?_, fun x y z h h' => ?_, fun x y h h' => ?_⟩
    · rw [h.1] at h; exact Bool.noConfusion h.2
    · exact ⟨h.1, h'.2⟩
    · cases x <;> cases y <;> simp_all
  | int k f _ _ _ hf =>
    exact ⟨fun _ => Int.lt_irrefl _, fun _ _ _ => Int.lt_trans,
      fun x y h1 h2 => hf x y (by word)⟩
  | uint k f _ _ _ hf =>
    exact ⟨fun _ => Int.lt_irrefl _, fun _ _ _ => Int.lt_trans,
      fun x y h1 h2 => hf x y (by word)⟩

theorem KeyOrder.strictWeakOrder (h : KeyOrder (GF := GF) Kt lt) : slices.StrictWeakOrder lt := by
  obtain ⟨h1, h2, h3⟩ := h.total
  refine ⟨h1, h2, ⟨fun x => ⟨h1 x, h1 x⟩, fun h => ⟨h.2, h.1⟩, fun h h' => ?_⟩⟩
  obtain rfl := h3 _ _ h.1 h.2
  exact h'

theorem KeyOrder.kind (h : KeyOrder (GF := GF) Kt lt) :
    go.NotLayoutModelled Kt ∧ ∃ k d, go.kindOf (_root_.Perennial.underlying Kt) = some k ∧
      reflect.directIfaceN 1 Kt = some d := by
  have hu : ∀ {u : go.GoType} [Kt ↓u u], _root_.Perennial.underlying Kt = u := go.is_underlying
  cases h with
  | str => exact ⟨inferInstance, 24, _, by rw [hu]; exact kindOf_string,
      reflect.directIfaceN_of_kind 0 kindOf_string (by omega) (by omega)⟩
  | bool => exact ⟨inferInstance, 1, _, by rw [hu]; exact kindOf_bool,
      reflect.directIfaceN_of_kind 0 kindOf_bool (by omega) (by omega)⟩
  | int k f hk | uint k f hk => exact ⟨inferInstance, k, _, by rw [hu]; exact hk,
      reflect.directIfaceN_of_kind 0 hk (by omega) (by omega)⟩

variable [package_sem : internal.fmtsort.Assumptions]

/-- `fmtsort.compare` orders the keys by `lt`. -/
theorem KeyOrder.comparesKeys (wp_compare : internal.fmtsort.compare.spec (GF := GF) (hG := hG))
    (h : KeyOrder (GF := GF) Kt lt) : internal.fmtsort.comparesKeys GF Kt lt := by
  cases h with
  | str => exact wp_compare.1
  | bool => exact wp_compare.2.1
  | int k f hk h1 h2 _ => exact wp_compare.2.2.1 k f hk h1 h2
  | uint k f hk h1 h2 _ => exact wp_compare.2.2.2 k f hk h1 h2

end keys

/-- The entries of a map can be listed in the order of their keys, for `HoldsTree.map`. -/
theorem exists_sorted_entries {K V : Type} [DecidableEq K] {lt : K → K → Prop}
    (hlt : (∀ x, ¬ lt x x) ∧ (∀ x y z, lt x y → lt y z → lt x z) ∧
      ∀ x y, ¬ lt x y → ¬ lt y x → x = y) (E : GMap K V) :
    ∃ l : List (K × V), (∀ k v, (k, v) ∈ l ↔ E !! k = some v) ∧
      l.Pairwise (fun a b => lt a.1 b.1) := by
  classical
  let le : K × V → K × V → Bool := fun a b => decide (¬ lt b.1 a.1)
  have hp : (E.toList.mergeSort le).Perm E.toList := List.mergeSort_perm _ _
  refine ⟨E.toList.mergeSort le, fun k v => (hp.mem_iff).trans (GMap.mem_toList E k v), ?_⟩
  have h1 : (E.toList.mergeSort le).Pairwise (fun a b => le a b = true) := by
    apply List.pairwise_mergeSort
    · intro a b c hab hbc
      simp only [le, decide_eq_true_eq] at hab hbc ⊢
      intro hca
      by_cases h : lt b.1 c.1
      · exact hab (hlt.2.1 _ _ _ h hca)
      · rw [hlt.2.2 _ _ h hbc] at hab
        exact hab hca
    · intro a b
      simp only [le, Bool.or_eq_true, decide_eq_true_eq]
      by_cases h : lt b.1 a.1
      · exact Or.inr fun h' => hlt.1 _ (hlt.2.1 _ _ _ h h')
      · exact Or.inl h
  have h2 : (E.toList.mergeSort le).Pairwise (fun a b => a.1 ≠ b.1) := by
    have h := (hp.map Prod.fst).nodup_iff.2 (GMap.toList_keys_nodup E)
    rwa [List.Nodup, List.pairwise_map] at h
  refine (h1.and h2).imp ?_
  rintro a b ⟨hab, hne⟩
  simp only [le, decide_eq_true_eq] at hab
  exact Classical.byContradiction fun h => hne (hlt.2.2 _ _ h hab)

/-- There is one list of a map's entries in the order of their keys: `Sort`'s is the tree's. -/
theorem sorted_entries_eq {K V : Type} [DecidableEq K] {lt : K → K → Prop}
    (hlt : (∀ x, ¬ lt x x) ∧ (∀ x y z, lt x y → lt y z → lt x z) ∧
      ∀ x y, ¬ lt x y → ¬ lt y x → x = y) {E : GMap K V}
    {es : List (reflect.MapEntry K V reflect.Value)} (hes : reflect.isEntries es E)
    (hs : ∀ (i j : Nat) ei ej, es[i]? = some ei → es[j]? = some ej → i < j → ¬ lt ej.key ei.key)
    {l : List (EntryTree (GF := GF) K V)}
    (hl : ∀ k v, (∃ e ∈ l, e.key = k ∧ e.elem = v) ↔ E !! k = some v)
    (hp : l.Pairwise (fun a b => lt a.key b.key)) :
    es.map (fun e => (e.key, e.elem)) = l.map (fun e => (e.key, e.elem)) := by
  have hn1 : (es.map (fun e => (e.key, e.elem))).Nodup := by
    have h := hes.1
    rw [List.Nodup, List.pairwise_map] at h ⊢
    exact h.imp fun hne he => hne (congrArg Prod.fst he)
  have hp2 : (l.map (fun e => (e.key, e.elem))).Pairwise (fun a b => lt a.1 b.1) := by
    rw [List.pairwise_map]; exact hp
  have hn2 : (l.map (fun e => (e.key, e.elem))).Nodup :=
    hp2.imp (fun {a b} hab he => by subst he; exact hlt.1 _ hab)
  have hm1 : ∀ p, p ∈ es.map (fun e => (e.key, e.elem)) ↔ E !! p.1 = some p.2 := by
    rintro ⟨k, v⟩
    rw [← hes.2 k v]
    simp
  have hm2 : ∀ p, p ∈ l.map (fun e => (e.key, e.elem)) ↔ E !! p.1 = some p.2 := by
    rintro ⟨k, v⟩
    rw [← hl k v]
    simp
  refine List.Perm.eq_of_pairwise (le := fun a b => ¬ lt b.1 a.1) ?_ ?_ ?_ ?_
  · rintro ⟨k, v⟩ ⟨k', v'⟩ ha hb h1 h2
    obtain rfl := hlt.2.2 _ _ h2 h1
    have ha := (hm1 _).1 ha
    have hb := (hm2 _).1 hb
    rw [ha] at hb
    obtain rfl := Option.some.inj hb
    rfl
  · rw [List.pairwise_map, List.pairwise_iff_getElem]
    intro i j hi hj hij
    exact hs i j _ _ (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hj) hij
  · exact hp2.imp fun {a b} h1 h2 => hlt.1 _ (hlt.2.1 _ _ _ h1 h2)
  · exact (List.perm_ext_iff_of_nodup hn1 hn2).2 fun p => (hm1 p).trans (hm2 p).symm

end types

end fmt

end Perennial
